module
public import Chemlib.Dynamics.PicardPositiveFlow

public import Chemlib.Kinetics.ChemicalMasterLargeDeviations
public import Chemlib.Kinetics.MassActionJacobian
public import Chemlib.Kinetics.PetriCRNComposition
public import Chemlib.Kinetics.SiphonClosure
public import Chemlib.Kinetics.DeficiencyZeroKernel
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Birch's theorem and deficiency-zero existence in every positive class
## Physical Scope

- **Premise structure**: The module records its explicit state spaces, inputs,
  parameters, and constitutive or structural laws.
- **Physical idealizations**: Chemistry assumptions appear only as named fields,
  typeclass instances, or theorem hypotheses in the module.
- **Validity regime**: Results apply exactly under the stated positivity, finiteness,
  regularity, and algebraic hypotheses, with units enforced by the imported types.
- **Failure modes**: Omitting a required field, hypothesis, or instance invalidates the
  associated construction or theorem conclusion.
- **Regime-independent results**: Algebraic consequences hold for every carrier that
  satisfies the module's explicit Lean interfaces and assumptions.
-/

@[expose] public section

namespace Chemlib.Kinetics.ReactionNetwork

noncomputable section

open Chemlib.Dynamics Chemlib.Foundations.Units Finset Filter
open scoped Topology

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  {x b x₀ : S → ℝ} {k : Rates R}

private def term (b x : ℝ) := x * (Real.log (x / b) - 1) + b

private theorem term_eq {v : ℝ} (hv : 0 < v) (u : ℝ) :
    term v u = u * Real.log u - u * Real.log v - u + v := by
  by_cases h : u = 0
  · simp [term, h]
  rw [term, Real.log_div h hv.ne']
  ring

/-- Expanded energy, valid at zero and even for signed arguments. -/
theorem energy_expanded (hb : IsPos b) (x : S → ℝ) :
    hornJacksonEnergy b x =
      ∑ i, (x i * Real.log (x i) - x i * Real.log (b i) - x i + b i) :=
  sum_congr rfl fun i _ => term_eq (hb i) _

/-- The logarithmic singularity is removable after multiplication by concentration. -/
theorem continuous_energy (hb : IsPos b) : Continuous (hornJacksonEnergy b) := by
  simp_rw [funext (energy_expanded hb)]
  apply continuous_finsetSum
  intro i _
  have hi : Continuous (fun x : S → ℝ => x i) := continuous_apply i
  exact (((Real.continuous_mul_log.comp hi).sub (hi.mul continuous_const)).sub hi).add
    continuous_const

private theorem term_bound {u v : ℝ} (hv : 0 < v) (hu : Real.exp 2 * v ≤ u) :
    u ≤ term v u := by
  have hp := (mul_pos (Real.exp_pos 2) hv).trans_le hu
  have hl := Real.log_le_log (Real.exp_pos 2) ((le_div_iff₀ hv).mpr hu)
  rw [Real.log_exp] at hl
  unfold term
  nlinarith

private theorem coord_bound (hb : IsPos b) (hx : ∀ i, 0 ≤ x i)
    (h : hornJacksonEnergy b x ≤ hornJacksonEnergy b x₀) (i : S) :
    x i ≤ max (Real.exp 2 * b i) (hornJacksonEnergy b x₀) := by
  rcases le_total (x i) (Real.exp 2 * b i) with hi | hi
  · exact le_max_of_le_left hi
  apply le_max_of_le_right
  refine (term_bound (hb i) hi).trans (le_trans ?_ h)
  change term (b i) (x i) ≤ ∑ j, term (b j) (x j)
  apply single_le_sum _ (mem_univ i)
  intro j _
  rcases (hx j).eq_or_lt with hj | hj
  · simp [term, ← hj, (hb j).le]
  exact (entropy_gap hj (hb j)).1

variable [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- The initial energy sublevel is a closed subset of an explicit compact box. -/
theorem compact_energy_sublevel (hb : IsPos b) (x₀ : S → ℝ) :
    IsCompact {x | N.ClosedCompatClass x₀ x ∧
      hornJacksonEnergy b x ≤ hornJacksonEnergy b x₀} := by
  let M := fun i => max (Real.exp 2 * b i) (hornJacksonEnergy b x₀)
  apply (isCompact_Icc (a := (0 : S → ℝ)) (b := M)).of_isClosed_subset
  · have h₁ : IsClosed {x : S → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h₂ : IsClosed {x | x - x₀ ∈ N.stoichSubspace} :=
      N.stoichSubspace.isClosed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const)
    exact (h₁.inter h₂).inter (isClosed_le (continuous_energy hb) continuous_const)
  exact fun _ h => ⟨h.1.1, coord_bound hb h.1.1 h.2⟩

private theorem minimum_exists (hb : IsPos b) (hx₀ : IsPos x₀) :
    ∃ x, N.ClosedCompatClass x₀ x ∧
      ∀ y, N.ClosedCompatClass x₀ y → hornJacksonEnergy b x ≤ hornJacksonEnergy b y := by
  have h₀ : N.ClosedCompatClass x₀ x₀ := ⟨fun i => (hx₀ i).le, by simp⟩
  obtain ⟨x, ⟨hx, he⟩, hm⟩ := (N.compact_energy_sublevel hb x₀).exists_isMinOn
    ⟨x₀, h₀, le_rfl⟩ (continuous_energy hb).continuousOn
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (hornJacksonEnergy b y) (hornJacksonEnergy b x₀) with h | h
  · exact hm ⟨hy, h⟩
  exact he.trans h

private theorem term_segment {u v w t : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (hw : 0 < w)
    (ht : 0 < t) (ht' : t ≤ 1) :
    term v ((1 - t) * u + t * w) ≤ (1 - t) * term v u + t * term v w := by
  have h := Real.convexOn_mul_log.2 (show u ∈ Set.Ici 0 from hu)
    (show w ∈ Set.Ici 0 from hw.le) (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  rw [term_eq hv, term_eq hv, term_eq hv]
  linarith

omit [DecidableEq S] in
private theorem boundary_segment (hb : IsPos b) (hx₀ : IsPos x₀) (hx : ∀ i, 0 ≤ x i)
    (i : S) (hi : x i = 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    hornJacksonEnergy b ((1 - t) • x + t • x₀) ≤
      (1 - t) * hornJacksonEnergy b x + t * hornJacksonEnergy b x₀ +
        t * x₀ i * Real.log t := by
  classical
  have h (j : S) :
      term (b j) ((1 - t) * x j + t * x₀ j) ≤
        (1 - t) * term (b j) (x j) + t * term (b j) (x₀ j) +
          if j = i then t * x₀ i * Real.log t else 0 := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, hi, mul_zero, zero_add, term_eq (hb i), term_eq (hb i),
        term_eq (hb i), Real.log_mul ht.ne' (hx₀ i).ne']
      exact le_of_eq (by ring)
    rw [ite_eq_right hj, add_zero]
    exact term_segment (hb j) (hx j) (hx₀ j) ht ht'
  simpa only [hornJacksonEnergy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, term,
    sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true] using
    sum_le_sum (s := univ) (fun j _ => h j)

private theorem minimum_pos (hb : IsPos b) (hx₀ : IsPos x₀) (hx : N.ClosedCompatClass x₀ x)
    (hm : ∀ y, N.ClosedCompatClass x₀ y → hornJacksonEnergy b x ≤ hornJacksonEnergy b y) :
    IsPos x := by
  intro i
  by_contra hn
  have hi := le_antisymm (not_lt.mp hn) (hx.1 i)
  have hl := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot ((hornJacksonEnergy b x - hornJacksonEnergy b x₀) / x₀ i))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht', hlog⟩ := (hp.and (hu.and hl)).exists
  have hc : N.ClosedCompatClass x₀ ((1 - t) • x + t • x₀) := by
    refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (hx.1 j))
      (mul_pos ht (hx₀ j)).le, ?_⟩
    rw [show (1 - t) • x + t • x₀ - x₀ = (1 - t) • (x - x₀) by
      simp only [smul_sub, sub_smul, one_smul]; abel]
    exact N.stoichSubspace.smul_mem _ hx.2
  have h := (hm _ hc).trans (boundary_segment hb hx₀ hx.1 i hi ht ht'.le)
  linarith [mul_lt_mul_of_pos_left ((lt_div_iff₀ (hx₀ i)).mp hlog) ht]

omit [DecidableEq S] in
private theorem energy_line (hb : IsPos b) (hx : IsPos x) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => hornJacksonEnergy b (x + t • v))
      ((Real.log ∘ x - Real.log ∘ b) ⬝ᵥ v) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i))
  have hp : (x + (0 : ℝ) • v) i / b i ≠ 0 := by
    simpa using (div_pos (hx i) (hb i)).ne'
  apply ((h.mul (((h.div_const (b i)).log hp).sub_const 1)).add_const (b i)).congr_deriv
  simp only [zero_smul, add_zero, Pi.sub_apply, Function.comp_apply,
    Real.log_div (hx i).ne' (hb i).ne']
  field_simp [(hx i).ne', (hb i).ne']
  ring

private theorem minimum_orthogonal (hb : IsPos b) (hx : N.PosCompatClass x₀ x)
    (hm : ∀ y, N.ClosedCompatClass x₀ y → hornJacksonEnergy b x ≤ hornJacksonEnergy b y)
    (v : S → ℝ) (hv : v ∈ N.stoichSubspace) :
    (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ v = 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (x + t • v) i := by
    apply eventually_all.mpr
    intro i
    have h : Continuous (fun t : ℝ => (x + t • v) i) := by fun_prop
    exact continuousAt_const.eventually_lt h.continuousAt (by simpa using hx.1 i)
  have hl : IsLocalMin (fun t : ℝ => hornJacksonEnergy b (x + t • v)) 0 := by
    filter_upwards [hp] with t ht
    simp only [zero_smul, add_zero]
    apply hm
    refine ⟨fun i => (ht i).le, ?_⟩
    rw [add_sub_right_comm]
    exact N.stoichSubspace.add_mem hx.2 (N.stoichSubspace.smul_mem t hv)
  exact hl.hasDerivAt_eq_zero (energy_line hb hx.1 v)

private theorem ratio_affinity (hb : IsPos b) (hx : IsPos x) (a : C) :
    Real.log (N.activityRatio b x a) =
      (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ (fun i => (N.complexVec a i : ℝ)) := by
  have hp {y : S → ℝ} (hy : IsPos y) : 0 < monomial (N.complexVec a) y :=
    prod_pos fun i _ => pow_pos (hy i) _
  rw [activityRatio, Real.log_div (hp hx).ne' (hp hb).ne', log_monomial_eq hx,
    log_monomial_eq hb, sub_dotProduct]

/-- Birch's theorem for the positive compatibility class through the initial state. -/
theorem birch_complexBalanced (hb : N.IsComplexBalanced k b) (hx₀ : IsPos x₀) :
    ∃ x, N.PosCompatClass x₀ x ∧ N.IsComplexBalanced k x := by
  obtain ⟨x, hc, hm⟩ := N.minimum_exists hb.1 hx₀
  have hx := N.minimum_pos hb.1 hx₀ hc hm
  have hp : N.PosCompatClass x₀ x := ⟨hx, hc.2⟩
  refine ⟨x, hp, N.balanced_of_ratio hb hx ?_⟩
  intro r
  have h := N.minimum_orthogonal hb.1 hp hm (N.rxnVec r)
    (Submodule.subset_span (Set.mem_range_self r))
  have pos (a) : 0 < N.activityRatio b x a :=
    div_pos (prod_pos fun i _ => pow_pos (hx i) _) (prod_pos fun i _ => pow_pos (hb.1 i) _)
  apply Real.log_injOn_pos (pos _) (pos _)
  rw [N.ratio_affinity hb.1 hx, N.ratio_affinity hb.1 hx, eq_comm, ← sub_eq_zero,
    ← dotProduct_sub]
  exact h

/-- Weak reversibility and deficiency zero give a unique positive equilibrium in each
positive compatibility class, and this equilibrium balances every complex. -/
theorem deficiency_zero_theorem (hk : PosRates k) (hd : N.deficiency = 0)
    (hwr : N.IsWeaklyReversible) (x₀ : S → ℝ) (hx₀ : IsPos x₀) :
    ∃! x, N.PosCompatClass x₀ x ∧ N.IsPosEquilibrium k x ∧ N.IsComplexBalanced k x := by
  obtain ⟨b, hb⟩ := N.exists_complexBalanced hk hd hwr
  obtain ⟨x, hc, hx⟩ := N.birch_complexBalanced hb hx₀
  refine ⟨x, ⟨hc, hx.isPosEquilibrium, hx⟩, ?_⟩
  rintro y ⟨hy, he, _⟩
  apply N.class_unique hk hx he
  exact ⟨hy.1, by simpa using N.stoichSubspace.sub_mem hy.2 hc.2⟩

/-- Energy relative to the class equilibrium dissipates along positive trajectories. -/
theorem deficiency_zero_dissipation (hk : PosRates k) (hd : N.deficiency = 0)
    (hwr : N.IsWeaklyReversible) (hx₀ : IsPos x₀)
    {u : ℝ → S → ℝ} (sol : IsGlobalForwardSolution (N.massActionVF k) x₀ u) :
    ∃ b, N.PosCompatClass x₀ b ∧ N.IsComplexBalanced k b ∧
      ∀ t > 0, IsPos (u t) →
        deriv (fun s => hornJacksonEnergy b (u s)) t ≤ 0 ∧
        (deriv (fun s => hornJacksonEnergy b (u s)) t = 0 ↔ N.IsComplexBalanced k (u t)) := by
  obtain ⟨b, ⟨hc, _, hb⟩, _⟩ := N.deficiency_zero_theorem hk hd hwr x₀ hx₀
  exact ⟨b, hc, hb, fun _ ht hu => N.energy_dissipation hk hb sol ht hu⟩

/-- The unique equilibrium as a family of concentration quantities in canonical units. -/
theorem deficiency_zero_quantity (hk : PosRates k) (hd : N.deficiency = 0)
    (hwr : N.IsWeaklyReversible) (c₀ : S → Quantity Concentration)
    (hc₀ : IsPos fun i => (c₀ i).value) :
    ∃! c : S → Quantity Concentration,
      N.PosCompatClass (fun i => (c₀ i).value) (fun i => (c i).value) ∧
      N.IsPosEquilibrium k (fun i => (c i).value) ∧
      N.IsComplexBalanced k (fun i => (c i).value) := by
  obtain ⟨x, hx, hu⟩ := N.deficiency_zero_theorem hk hd hwr _ hc₀
  refine ⟨fun i => ⟨x i⟩, hx, fun c hc => ?_⟩
  exact funext fun i => Quantity.ext (congrFun (hu (fun j => (c j).value) hc) i)


end

noncomputable section


open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Kinetics.ReactionNetworkSystem

variable {M S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem M S] (m : M)

/-- Each positive compatibility class has a stationary Poisson law whose channel
fluxes belong to the nonnegative steady cone, with strictly positive deviation cost
at every other positive concentration. -/
theorem equilibrium_with_cost (hd : (toNetwork m).deficiency = 0)
    (hw : (toNetwork m).IsWeaklyReversible) {x : S → ℝ} (hx : IsPos x) :
    ∃ b, (toNetwork m).PosCompatClass x b ∧
      massActionFlux m b ∈ (toNetwork m).steadyFluxCone ∧
      (∀ V > 0, ∀ n, (toNetwork m).master (rateConst m) V (poissonWeight V b) n = 0) ∧
      ∀ y, IsPos y → y ≠ b → 0 < poissonRate b y := by
  obtain ⟨b, ⟨hc, he, hb⟩, _⟩ :=
    (toNetwork m).deficiency_zero_theorem (rateConst_pos m) hd hw x hx
  have h := complexBalanced_of_steady m he.1 hd he.2
  exact ⟨b, hc, system_steadyFlux m h,
    fun _ hv => (stationary_energy_bridge (toNetwork m) hb hx).1 _ hv,
    fun _ hy hne => poissonRate_pos_of_balance m h hy hne⟩

/-- Excluding all siphons in the possibly depleted set recovers positive balance
and makes every logarithmic channel sensitivity well defined. -/
theorem equilibrium_elasticity (hd : (toNetwork m).deficiency = 0)
    (W : Finset S) (hw : (toNetwork m).greatestSiphon W = ∅)
    (c : S → Quantity Concentration) (hc : ∀ i, 0 ≤ c i) (hout : ∀ i ∉ W, 0 < c i)
    (hs : netFlux m (fun i => (c i).value) = 0) :
    let x := fun i => (c i).value
    ReactionNetworkSystem.IsComplexBalanced m x ∧
      ∀ (r : ReactionLabel m) j, HasDerivAt (fun t : ℝ => Real.log (massActionFlux m
        (x + (Real.exp t - 1) • (x j • Pi.single j 1)) r))
        ((toNetwork m).complexVec ((toNetwork m).source r) j : ℝ) 0 := by
  have hx : IsPos (fun i => (c i).value) := fun i =>
    (toNetwork m).concentration_persistence W c hc hout (rateConst_pos m) hs i (by simp [hw])
  exact ⟨complexBalanced_of_steady m hx hd hs, system_elasticity m hx⟩

/-- Molar thermal energy times the Poisson cost per volume gives a free energy density. -/
def excessEnergyDensity (rt : Quantity MolarEnergy) (b x : S → ℝ) : Quantity Pressure :=
  Quantity.cast (by dim_eq) (rt * (⟨poissonRate b x⟩ : Quantity Concentration))

omit [DecidableEq S] in
/-- Free energy density in SI units for concentration coordinates in SI. -/
@[chemlib_simp] theorem excessEnergyDensity_value (rt : Quantity MolarEnergy) (b x : S → ℝ) :
    (excessEnergyDensity rt b x).value = rt.value * poissonRate b x := rfl

omit [DecidableEq S] in
/-- The pressure reading converts the thermal scale and concentration cost together. -/
@[chemlib_simp] theorem toUnits_excessEnergyDensity (u : UnitScale)
    (rt : Quantity MolarEnergy) (b x : S → ℝ) :
    toUnits u (excessEnergyDensity rt b x) =
      toUnits u rt * toUnits u (⟨poissonRate b x⟩ : Quantity Concentration) := by
  unfold excessEnergyDensity
  chemlib_units

/-- The balanced state uniquely minimizes free energy density at positive temperature. -/
theorem excessEnergyDensity_pos {rt : Quantity MolarEnergy} (ht : 0 < rt.value)
    {b x : S → ℝ} (hb : ReactionNetworkSystem.IsComplexBalanced m b)
    (hx : IsPos x) (hne : x ≠ b) : 0 < (excessEnergyDensity rt b x).value :=
  mul_pos ht (poissonRate_pos_of_balance m hb hx hne)

end

end Chemlib.Kinetics.ReactionNetwork

set_option linter.hashCommand false in
#lint only docBlame

namespace Chemlib.Kinetics.DeficiencyZeroExistence

open Chemlib.Dynamics ReactionNetworkSystem

/-- A positive conserved pool gives a global absolutely continuous trajectory
with the same pool value at all nonnegative times. -/
theorem conservative_solution {M S : Type*} [Fintype S] [DecidableEq S]
    [ReactionNetworkSystem M S] (m : M) {x₀ w : S → ℝ}
    (h₀ : ∀ i, 0 ≤ x₀ i) (hw : ∀ i, 0 < w i)
    (hc : ∀ r : ReactionLabel m, ∑ i, w i * (toNetwork m).rxnVec r i = 0) :
    ∃ x, IsCaratheodoryForwardSolution (fun _ => netFlux m) x₀ x ∧
      ∀ t ≥ 0, (∀ i, 0 ≤ x t i) ∧ ∑ i, w i * x t i = ∑ i, w i * x₀ i := by
  obtain ⟨x, hx, hm⟩ := PicardPositiveFlow.system_global m h₀ hw hc
  exact ⟨x, IsGlobalForwardSolution.massAction_caratheodory hx, hm⟩

/-- The deficiency-zero equilibrium remains stationary with real exponents. -/
theorem real_stationary {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
    {k : Rates R} (hk : PosRates k) (hd : N.deficiency = 0) (hw : N.IsWeaklyReversible)
    {x₀ : S → ℝ} (hx : IsPos x₀) :
    ∃ x, N.PosCompatClass x₀ x ∧ N.toRealNetwork.massActionVFR k x = 0 := by
  obtain ⟨x, ⟨hc, he, _⟩, _⟩ := ReactionNetwork.deficiency_zero_theorem N hk hd hw x₀ hx
  exact ⟨x, hc, by rw [ReactionNetwork.massActionVFR_eq_massActionVF, he.2]⟩

end Chemlib.Kinetics.DeficiencyZeroExistence
