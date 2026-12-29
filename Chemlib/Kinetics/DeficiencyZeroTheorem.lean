module
public import Chemlib.Bridges.StoichiometricSystemInterface
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Dynamics.Flow
public import Chemlib.Kinetics.DetailedBalance

/-! # Deficiency zero and complex balance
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

set_option linter.style.longFileDefValue 800

@[expose] public section

noncomputable section

namespace Chemlib.Kinetics.ReactionNetwork

open Chemlib.Dynamics Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Module LinearMap

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
  {k : Rates R} {x b : S → ℝ}

/-- Rank preservation concerns the restriction of the complex map to incidence fluxes. -/
theorem deficiency_zero_iff_rank :
    N.deficiency = 0 ↔
      finrank ℝ (range (N.complexMap.comp N.incidenceMap)) =
        finrank ℝ (range N.incidenceMap) := by
  rw [deficiency, Submodule.finrank_eq_zero, inf_comm, ← disjoint_iff, range_comp]
  constructor
  · intro h
    rw [← range_domRestrict]
    exact LinearMap.finrank_range_of_inj (injective_domRestrict_iff.mpr h)
  · exact fun h => Submodule.disjoint_ker_of_finrank_le _ h.ge

/-- The only invisible net complex flux at deficiency zero is zero. -/
theorem deficiency_zero_kernel (h : N.deficiency = 0) :
    ker N.complexMap ⊓ range N.incidenceMap = ⊥ :=
  Submodule.finrank_eq_zero.mp h

/-- Every positive steady state balances complexes, without a reversibility assumption. -/
theorem complexBalanced_of_deficiency_zero (h : N.deficiency = 0)
    (he : N.IsPosEquilibrium k x) : N.IsComplexBalanced k x := by
  refine ⟨he.1, ?_⟩
  apply Submodule.mem_bot ℝ |>.mp
  rw [← N.deficiency_zero_kernel h]
  exact ⟨he.2, _, rfl⟩

/-- Testing net complex production against any function of the complex labels. -/
theorem laplacian_test (k : Rates R) (x : S → ℝ) (f : C → ℝ) :
    f ⬝ᵥ N.laplacian k (fun a => monomial (N.complexVec a) x) =
      ∑ r, k r * monomial (N.complexVec (N.source r)) x *
        (f (N.target r) - f (N.source r)) := by
  change f ⬝ᵥ (∑ r, (k r * monomial (N.complexVec (N.source r)) x) •
    N.incidenceColumn r) = _
  simp [dotProduct_sum, dotProduct_smul, incidenceColumn, dotProduct_sub, dotProduct_single]

/-- The scalar entropy gap is strict off the diagonal. -/
theorem entropy_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ u * (Real.log (u / v) - 1) + v ∧
      (u * (Real.log (u / v) - 1) + v = 0 ↔ u = v) := by
  by_cases e : u = v
  · subst v
    simp
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hv hu) (mt (div_eq_one_iff_eq hu.ne').mp (Ne.symm e))) hu
  rw [Real.log_div hv.ne' hu.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne'] at h
  rw [Real.log_div hu.ne' hv.ne']
  have ht : 0 < u * (Real.log u - Real.log v - 1) + v := by linarith
  exact ⟨ht.le, iff_of_false ht.ne' e⟩

omit [DecidableEq S] in
/-- The reference uniquely minimizes the energy, including on any class containing it. -/
theorem energy_zero_iff (hb : IsPos b) (hx : IsPos x) :
    hornJacksonEnergy b x = 0 ↔ x = b := by
  rw [hornJacksonEnergy, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (entropy_gap (hx i) (hb i)).1)]
  simp only [Finset.mem_univ, forall_const, funext_iff]
  exact forall_congr' fun i => (entropy_gap (hx i) (hb i)).2

omit [DecidableEq S] in
/-- Changing reference subtracts precisely the tangent plane. -/
theorem energy_tangent {z : S → ℝ} (hb : IsPos b) (hx : IsPos x) (hz : IsPos z) :
    hornJacksonEnergy b x = hornJacksonEnergy b z +
      (Real.log ∘ z - Real.log ∘ b) ⬝ᵥ (x - z) + hornJacksonEnergy z x := by
  simp only [hornJacksonEnergy, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Function.comp_apply, Real.log_div (hx i).ne' (hb i).ne',
    Real.log_div (hz i).ne' (hb i).ne', Real.log_div (hx i).ne' (hz i).ne']
  ring

omit [DecidableEq S] in
/-- Strict convexity on the positive orthant. -/
theorem energy_strictConvex (hb : IsPos b) :
    StrictConvexOn ℝ {x : S → ℝ | IsPos x} (hornJacksonEnergy b) := by
  constructor
  · intro u hu v hv a d ha hd had i
    rcases ha.eq_or_lt with h | h
    · subst a
      simp only [zero_add] at had
      simpa [had] using hv i
    exact add_pos_of_pos_of_nonneg (mul_pos h (hu i)) (mul_nonneg hd (hv i).le)
  intro u hu v hv huv a d ha hd had
  let z := a • u + d • v
  have hz : IsPos z := fun i => add_pos (mul_pos ha (hu i)) (mul_pos hd (hv i))
  have h₁ := hornJacksonEnergy_nonneg hz (fun i => (hu i).le)
  have h₂ := hornJacksonEnergy_nonneg hz (fun i => (hv i).le)
  have strict : 0 < a * hornJacksonEnergy z u + d * hornJacksonEnergy z v := by
    rcases h₁.eq_or_lt with he | he
    · have hne : v ≠ z := fun e => huv (((energy_zero_iff hz hu).mp he.symm).trans e.symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h₁)
        (mul_pos hd (lt_of_le_of_ne h₂ (Ne.symm (mt (energy_zero_iff hz hv).mp hne))))
    exact add_pos_of_pos_of_nonneg (mul_pos ha he) (mul_nonneg hd.le h₂)
  let g := Real.log ∘ z - Real.log ∘ b
  have cancel : a * (g ⬝ᵥ (u - z)) + d * (g ⬝ᵥ (v - z)) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul d, ← dotProduct_smul, ← dotProduct_smul,
      ← dotProduct_add, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, had, one_smul]
    exact by simp [z]
  change hornJacksonEnergy b z < a * hornJacksonEnergy b u + d * hornJacksonEnergy b v
  rw [energy_tangent hb hu hz, energy_tangent hb hv hz]
  dsimp [g] at cancel
  linarith [congrArg (fun t => t * hornJacksonEnergy b z) had]

omit [DecidableEq S] in
private theorem mono_pos (hx : IsPos x) (y : S → ℕ) : 0 < monomial y x :=
  Finset.prod_pos fun i _ => pow_pos (hx i) _

/-- Ratio of complex activities at the current and reference states. -/
def activityRatio (b x : S → ℝ) (a : C) :=
  monomial (N.complexVec a) x / monomial (N.complexVec a) b

private theorem ratio_pos (hb : IsPos b) (hx : IsPos x) (a : C) :
    0 < N.activityRatio b x a := div_pos (mono_pos hx _) (mono_pos hb _)

private theorem affinity (hb : IsPos b) (hx : IsPos x) (r : R) :
    (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ N.rxnVec r =
      Real.log (N.activityRatio b x (N.target r)) -
        Real.log (N.activityRatio b x (N.source r)) := by
  have aux (a : C) : Real.log (N.activityRatio b x a) =
      ∑ i, (Real.log (x i) - Real.log (b i)) * (N.complexVec a i : ℝ) := by
    rw [activityRatio, Real.log_div (mono_pos hx _).ne' (mono_pos hb _).ne', monomial,
      monomial, Real.log_prod (fun i _ => (pow_pos (hx i) _).ne'),
      Real.log_prod (fun i _ => (pow_pos (hb i) _).ne'), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_pow, Real.log_pow]
    ring
  rw [aux, aux, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

/-- Directional derivative of the Horn–Jackson energy along the vector field. -/
def energySlope (k : Rates R) (b x : S → ℝ) :=
  (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ N.massActionVF k x

private theorem slope_identity (hb : N.IsComplexBalanced k b) (hx : IsPos x) :
    -N.energySlope k b x =
      ∑ r, k r * monomial (N.complexVec (N.source r)) b *
        (N.activityRatio b x (N.source r) *
          (Real.log (N.activityRatio b x (N.source r) / N.activityRatio b x (N.target r)) - 1)
          + N.activityRatio b x (N.target r)) := by
  have hz := N.laplacian_test k b (N.activityRatio b x)
  rw [hb.2, dotProduct_zero] at hz
  rw [energySlope, massActionVF_eq_sum, dotProduct_sum, ← Finset.sum_neg_distrib,
    ← add_zero (∑ _r : R, _)]
  rw [hz, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [dotProduct_smul, smul_eq_mul, N.affinity hb.1 hx,
    Real.log_div (N.ratio_pos hb.1 hx _).ne' (N.ratio_pos hb.1 hx _).ne']
  have he : monomial (N.complexVec (N.source r)) x =
      monomial (N.complexVec (N.source r)) b * N.activityRatio b x (N.source r) :=
    (mul_div_cancel₀ _ (mono_pos hb.1 _).ne').symm
  rw [he]
  ring

/-- Dissipation is strict unless relative activities agree on every reaction. -/
theorem slope_criterion (hk : PosRates k) (hb : N.IsComplexBalanced k b) (hx : IsPos x) :
    N.energySlope k b x ≤ 0 ∧ (N.energySlope k b x = 0 ↔
      ∀ r, N.activityRatio b x (N.source r) = N.activityRatio b x (N.target r)) := by
  have hp := N.ratio_pos hb.1 hx
  have hw (r : R) := mul_pos (hk r) (mono_pos hb.1 (N.complexVec (N.source r)))
  rw [← neg_nonneg, ← neg_eq_zero, N.slope_identity hb hx]
  have hn (r : R) (_ : r ∈ Finset.univ) := mul_nonneg (hw r).le
    (entropy_gap (hp (N.source r)) (hp (N.target r))).1
  refine ⟨Finset.sum_nonneg hn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro r
  rw [mul_eq_zero, or_iff_right (hw r).ne', (entropy_gap (hp _) (hp _)).2]

/-- Transport complex balance along an edgewise constant activity ratio. -/
theorem balanced_of_ratio (hb : N.IsComplexBalanced k b) (hx : IsPos x)
    (he : ∀ r, N.activityRatio b x (N.source r) = N.activityRatio b x (N.target r)) :
    N.IsComplexBalanced k x := by
  refine ⟨hx, ?_⟩
  ext a
  let f : C → ℝ := Pi.single a 1
  have hz := N.laplacian_test k b (fun c => f c * N.activityRatio b x c)
  rw [hb.2, dotProduct_zero] at hz
  have ht := N.laplacian_test k x f
  rw [show f = Pi.single a 1 from rfl, single_dotProduct, one_mul] at ht
  rw [ht, Pi.zero_apply, hz]
  apply Finset.sum_congr rfl
  intro r _
  rw [← he r, ← sub_mul, activityRatio]
  dsimp [f]
  field_simp [(mono_pos hb.1 (N.complexVec (N.source r))).ne']

/-- Equality of the energy derivative characterizes complex balance. -/
theorem slope_zero_iff (hk : PosRates k) (hb : N.IsComplexBalanced k b) (hx : IsPos x) :
    N.energySlope k b x = 0 ↔ N.IsComplexBalanced k x := by
  refine ⟨fun h => N.balanced_of_ratio hb hx ((N.slope_criterion hk hb hx).2.mp h), ?_⟩
  intro h
  rw [energySlope, (IsComplexBalanced.isPosEquilibrium N h).2, dotProduct_zero]

/-- Logarithmic affinity vanishes on the entire stoichiometric subspace. -/
theorem equilibrium_orthogonal (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    (he : N.IsPosEquilibrium k x) {v : S → ℝ} (hv : v ∈ N.stoichSubspace) :
    (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ v = 0 := by
  have hr := (N.slope_criterion hk hb he.1).2.mp
    (by rw [energySlope, he.2, dotProduct_zero])
  have h : N.stoichSubspace ≤ ker (dotProductEquiv ℝ S (Real.log ∘ x - Real.log ∘ b)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change (Real.log ∘ x - Real.log ∘ b) ⬝ᵥ N.rxnVec r = 0
    rw [N.affinity hb.1 he.1, hr r, sub_self]
  exact h hv

/-- A positive equilibrium witness is unique in its class at deficiency zero. -/
theorem class_unique (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    (he : N.IsPosEquilibrium k x) (hc : N.PosCompatClass b x) : x = b := by
  have h := energy_tangent hb.1 hb.1 he.1
  rw [hornJacksonEnergy_self hb.1, ← neg_sub x b, dotProduct_neg,
    N.equilibrium_orthogonal hk hb he hc.2] at h
  apply (energy_zero_iff hb.1 he.1).mp
  linarith [hornJacksonEnergy_nonneg hb.1 (fun i => (he.1 i).le),
    hornJacksonEnergy_nonneg he.1 (fun i => (hb.1 i).le)]

/-- A positive trajectory differentiates the energy by the logarithmic affinity. -/
theorem energy_hasDerivAt (hb : IsPos b) {u : ℝ → S → ℝ} {t : ℝ}
    (hu : IsPos (u t)) (hd : HasDerivAt u (N.massActionVF k (u t)) t) :
    HasDerivAt (fun s => hornJacksonEnergy b (u s)) (N.energySlope k b (u t)) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have h := hasDerivAt_pi.mp hd i
  apply ((h.mul (((h.div_const (b i)).log
    (div_pos (hu i) (hb i)).ne').sub_const 1)).add_const (b i)).congr_deriv
  simp only [Pi.sub_apply, Function.comp_apply, Real.log_div (hu i).ne' (hb i).ne']
  field_simp [(hu i).ne', (hb i).ne']
  ring

/-- Global forward solutions dissipate energy at every positive time in the orthant. -/
theorem energy_dissipation (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    {u : ℝ → S → ℝ} (sol : IsGlobalForwardSolution (N.massActionVF k) x u)
    {t : ℝ} (ht : 0 < t) (hu : IsPos (u t)) :
    deriv (fun s => hornJacksonEnergy b (u s)) t ≤ 0 ∧
      (deriv (fun s => hornJacksonEnergy b (u s)) t = 0 ↔ N.IsComplexBalanced k (u t)) := by
  rw [(N.energy_hasDerivAt hb.1 hu (sol.2 t ht)).deriv]
  exact ⟨(N.slope_criterion hk hb hu).1, N.slope_zero_iff hk hb hu⟩

/-- Every positive periodic orbit of a complex-balanced system is constant. -/
theorem periodic_constant (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    {u : ℝ → S → ℝ} (hu : ∀ t, IsPos (u t))
    (hd : ∀ t, HasDerivAt u (N.massActionVF k (u t)) t)
    {T : ℝ} (ht : 0 < T) (hp : Function.Periodic u T) (s t : ℝ) : u s = u t := by
  let E := fun t => hornJacksonEnergy b (u t)
  have de (r : ℝ) := N.energy_hasDerivAt hb.1 (hu r) (hd r)
  have ha : Antitone E := antitone_of_deriv_nonpos (fun r => (de r).differentiableAt)
    fun r => (de r).deriv.le.trans (N.slope_criterion hk hb (hu r)).1
  have le (r q : ℝ) : E q ≤ E r := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - q) / T)
    have h : r ≤ q + n • T := by
      rw [nsmul_eq_mul]
      linarith [(div_lt_iff₀ ht).mp hn]
    have e : E (q + n • T) = E q := congrArg (hornJacksonEnergy b) (hp.nsmul n q)
    exact e.symm.trans_le (ha h)
  have eq : E = fun _ => E 0 := funext fun r => le_antisymm (le 0 r) (le r 0)
  apply is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) _ s t
  intro r
  have hz : deriv E r = 0 := by rw [eq, deriv_const]
  rw [(hd r).deriv]
  exact (IsComplexBalanced.isPosEquilibrium N ((N.slope_zero_iff hk hb (hu r)).mp
    ((de r).deriv.symm.trans hz))).2

/-- A positive balanced flux cannot cross a cut without a return path. -/
theorem weaklyReversible_of_balance (hk : PosRates k) (hb : N.IsComplexBalanced k b) :
    N.IsWeaklyReversible := by
  classical
  intro r
  let f := fun c => if N.Reaches (N.target r) c then (1 : ℝ) else 0
  have hz := N.laplacian_test k b f
  rw [hb.2, dotProduct_zero] at hz
  have hn (j : R) (_ : j ∈ Finset.univ) :
      0 ≤ k j * monomial (N.complexVec (N.source j)) b *
        (f (N.target j) - f (N.source j)) := by
    apply mul_nonneg (mul_pos (hk j) (mono_pos hb.1 _)).le
    apply sub_nonneg.mpr
    by_cases h : N.Reaches (N.target r) (N.source j)
    · have h' : N.Reaches (N.target r) (N.target j) := h.tail ⟨j, rfl, rfl⟩
      simp [f, h, h']
    simp [f, h]
    split <;> norm_num
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz.symm r (Finset.mem_univ _)
  by_contra h
  have ht : N.Reaches (N.target r) (N.target r) := .refl
  simp [f, ht, h, (hk r).ne', (mono_pos hb.1 _).ne'] at he

/-- Deficiency zero with positive rates. Existence in the class is supplied by a positive
steady-state witness. No Brouwer fixed-point theorem is assumed in Lean 4.36. -/
theorem deficiency_zero_with_witness (hk : PosRates k) (h : N.deficiency = 0)
    (hb : N.IsPosEquilibrium k b) :
    N.IsWeaklyReversible ∧ N.IsComplexBalanced k b ∧
      ∀ x, N.PosCompatClass b x → N.IsPosEquilibrium k x → x = b := by
  have hc := N.complexBalanced_of_deficiency_zero h hb
  exact ⟨N.weaklyReversible_of_balance hk hc, hc, fun _ hx he => N.class_unique hk hc he hx⟩

/-- Concentration ratios in the logarithmic gradient are unit independent. -/
theorem log_ratio_units (u : UnitScale) (c ref : Quantity Concentration) :
    Real.log (toUnits u c / toUnits u ref) = Real.log (c.value / ref.value) := by
  rw [dimensionless_ratio_unit_invariant]

/-- A reaction rate integrated over a time step has concentration units in every system. -/
theorem rate_step_units (u : UnitScale) (v : Quantity ReactionRate) (t : Quantity (base .time)) :
    toUnits u (Quantity.cast (show ReactionRate + base .time = Concentration by dim_eq) (v * t)) =
      toUnits u v * toUnits u t := by
  rw [toUnits_cast, toUnits_mul]

private theorem linked_difference {a d : C} (h : N.linkageClassOf a = N.linkageClassOf d) :
    Pi.single d (1 : ℝ) - Pi.single a 1 ∈ range N.incidenceMap := by
  have he : Relation.EqvGen N.HasEdge a d := Quotient.exact h
  clear h
  induction he with
  | rel a d h =>
    obtain ⟨r, rfl, rfl⟩ := h
    exact ⟨Pi.single r 1, N.incidenceMap_single r⟩
  | refl => simp
  | symm _ _ _ ih => simpa using (range N.incidenceMap).neg_mem ih
  | trans _ _ _ _ _ ih ij =>
    simpa using (range N.incidenceMap).add_mem ij ih

private theorem basis_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
      ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]

/-- The incidence image has codimension equal to the number of linkage classes,
including isolated vertices. -/
theorem incidence_rank :
    finrank ℝ (range N.incidenceMap) + N.numLinkageClasses = Fintype.card C := by
  classical
  let : Fintype N.LinkageClass := Fintype.ofFinite _
  let p : (C → ℝ) →ₗ[ℝ] (N.LinkageClass → ℝ) :=
    columnMap fun c => Pi.single (N.linkageClassOf c) 1
  let j : (N.LinkageClass → ℝ) →ₗ[ℝ] (C → ℝ) :=
    columnMap fun a => Pi.single a.out 1
  have hp (c : C) : p (Pi.single c 1) = Pi.single (N.linkageClassOf c) 1 :=
    columnMap_single _ _
  have hj (a : N.LinkageClass) : j (Pi.single a 1) = Pi.single a.out 1 :=
    columnMap_single _ _
  have ho (a : N.LinkageClass) : N.linkageClassOf a.out = a := Quotient.out_eq _
  have sur : Function.Surjective p := by
    intro v
    refine ⟨j v, ?_⟩
    conv_lhs => rw [← basis_expand v]
    simp only [map_sum, map_smul, hj, hp, ho]
    exact basis_expand v
  have hk : ker p = range N.incidenceMap := by
    apply le_antisymm
    · intro v hv
      have hz : p v = 0 := hv
      rw [← sub_zero v, ← map_zero j, ← hz]
      rw [← basis_expand v]
      simp only [map_sum, map_smul, hp, hj, ← Finset.sum_sub_distrib, ← smul_sub]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (N.linked_difference (ho _))
    · rintro _ ⟨v, rfl⟩
      change p (∑ r, v r • N.incidenceColumn r) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro r _
      have e : N.linkageClassOf (N.source r) = N.linkageClassOf (N.target r) :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨r, rfl, rfl⟩)
      rw [map_smul, incidenceColumn, map_sub, hp, hp, e, sub_self, smul_zero]
  have hr := p.finrank_range_add_finrank_ker
  rw [hk, range_eq_top.mpr sur, finrank_top, finrank_pi, finrank_pi, add_comm] at hr
  simpa [numLinkageClasses, Nat.card_eq_fintype_card] using hr

/-- In any positive class containing a steady state, that state uniquely minimizes the
energy measured relative to any complex-balanced reference, even in another class. -/
theorem class_minimum (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    (he : N.IsPosEquilibrium k x) {a y : S → ℝ}
    (cx : N.PosCompatClass a x) (cy : N.PosCompatClass a y) :
    hornJacksonEnergy b x ≤ hornJacksonEnergy b y ∧
      (hornJacksonEnergy b x = hornJacksonEnergy b y ↔ y = x) := by
  have hv : y - x ∈ N.stoichSubspace := by
    simpa only [sub_sub_sub_cancel_right] using N.stoichSubspace.sub_mem cy.2 cx.2
  rw [energy_tangent hb.1 cy.1 he.1, N.equilibrium_orthogonal hk hb he hv, add_zero]
  exact ⟨le_add_of_nonneg_right (hornJacksonEnergy_nonneg he.1 (fun i => (cy.1 i).le)),
    by rw [eq_comm, add_eq_left, energy_zero_iff he.1 cy.1]⟩

/-- No two distinct positive steady states can belong to the same compatibility class. -/
theorem steady_states_unique (hk : PosRates k) (hb : N.IsComplexBalanced k b)
    {a y : S → ℝ} (cx : N.PosCompatClass a x) (cy : N.PosCompatClass a y)
    (ex : N.IsPosEquilibrium k x) (ey : N.IsPosEquilibrium k y) : x = y := by
  have hx := N.class_minimum hk hb ex cx cy
  have hy := N.class_minimum hk hb ey cy cx
  exact hy.2.mp (le_antisymm hy.1 hx.1)

/-- The composite map spans exactly the species reaction vectors. -/
theorem stoich_range : range (N.complexMap.comp N.incidenceMap) = N.stoichSubspace := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change N.complexMap (∑ r, v r • N.incidenceColumn r) ∈ N.stoichSubspace
    rw [map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul, complexMap_incidenceColumn]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact ⟨Pi.single r 1, by simp⟩

/-- The familiar zero-deficiency count in terms of stoichiometric dimension. -/
theorem deficiency_zero_iff_count :
    N.deficiency = 0 ↔
      finrank ℝ N.stoichSubspace + N.numLinkageClasses = Fintype.card C := by
  rw [N.deficiency_zero_iff_rank, N.stoich_range, ← N.incidence_rank, Nat.add_right_cancel_iff]

end Chemlib.Kinetics.ReactionNetwork

end

set_option linter.hashCommand false in
#lint only docBlame

noncomputable section

namespace Chemlib.Kinetics

open Chemlib.Foundations Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S]

/-- The integer stoichiometric matrix acts on the channel flux vector. -/
theorem stoich_change [ReactionNetworkSystem N S] (n : N) (x : S → ℝ) :
    StoichiometricSystem.change (StoichiometricSystem.KineticStoich.mk (toNetwork n))
      (massActionFlux n x) = netFlux n x :=
  StoichiometricSystem.change_massAction (toNetwork n) (rateConst n) x

/-- A conserved weight annihilates production at every concentration. -/
theorem conserved_weight [ReactionNetworkSystem N S] (n : N) (x w : S → ℝ)
    (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (StoichiometryBridge.netStoichMatrix (toNetwork n)))) :
    dotProduct w (netFlux n x) = 0 := by
  have hm := netFlux_mem n x
  rw [← StoichiometryBridge.stoichSubspace_netStoichMatrix_eq] at hm
  chemlib_stoich

/-- Global forward solutions use the same vector field in both presentations. -/
theorem solution_iff [ReactionNetworkSystem N S] (n : N) (x₀ : S → ℝ) (x : ℝ → S → ℝ) :
    Dynamics.IsGlobalForwardSolution (netFlux n) x₀ x ↔
      Dynamics.IsGlobalForwardSolution ((toNetwork n).massActionVF (rateConst n)) x₀ x :=
  Iff.rfl

/-- The deficiency criterion expressed using the family's complex count. -/
theorem zero_iff_count [ReactionNetworkSystem N S] (n : N) :
    (toNetwork n).deficiency = 0 ↔
      Module.finrank ℝ (toNetwork n).stoichSubspace + (toNetwork n).numLinkageClasses =
        Fintype.card (ComplexLabel n) :=
  (toNetwork n).deficiency_zero_iff_count

/-- A positive steady witness at deficiency zero forces weak reversibility. -/
theorem weaklyReversible_of_steady [ReactionNetworkSystem N S] (n : N) {x : S → ℝ}
    (hd : (toNetwork n).deficiency = 0) (hp : IsPos x) (hz : netFlux n x = 0) :
    (toNetwork n).IsWeaklyReversible :=
  ((toNetwork n).deficiency_zero_with_witness (positiveRates n) hd ⟨hp, hz⟩).1

/-- Positive steady states are unique within a compatibility class at deficiency zero. -/
theorem unique_steady [ReactionNetworkSystem N S] (n : N) {x y : S → ℝ}
    (hd : (toNetwork n).deficiency = 0) (hp : IsPos x) (hx : netFlux n x = 0)
    (hy : (toNetwork n).PosCompatClass x y) (hz : netFlux n y = 0) : y = x :=
  ((toNetwork n).deficiency_zero_with_witness (positiveRates n) hd
    ⟨hp, hx⟩).2.2 y hy ⟨hy.1, hz⟩

end ReactionNetworkSystem

end Chemlib.Kinetics

end
