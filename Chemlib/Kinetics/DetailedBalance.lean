/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Kinetics.ReversibleClass
public import Chemlib.Kinetics.EquilibriumFromKinetics
public import Chemlib.Dynamics.DetailedBalance
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Chemlib.Foundations.StoichiometricSystemInterface
public import Chemlib.Foundations.QuantityBridge

/-!
# Detailed balance for reversible mass-action networks

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; a finite reaction network `N`, a rate
  pair `k : R → RatePair` with positive forward and reverse coefficients, and the predicates
  `Balanced` and `IsPos` carry the hypotheses.
- **Physical idealizations**: Each labelled reversible step is one elementary channel with its own
  pair of coefficients, several channels may share endpoints, concentrations are positive and
  dimensionless, and the deterministic dynamics sums the two opposing mass-action fluxes with
  signed stoichiometric increments.
- **Validity regime**: Finite types with decidable equality; the chemical-potential form needs a
  positive gas constant and a positive absolute temperature.
- **Failure modes**: When two channels share endpoints, per-channel detailed balance is strictly
  stronger than detailed balance of the summed pair fluxes, so the pair criterion does not descend
  to individual coefficients.
- **Regime-independent results**: The stoichiometry determines the cycle space itself, so
  statements about real dependencies among the stoichiometric columns hold independently of the
  rates. Whether the Wegscheider cycle criterion is satisfied does depend on the numerical rate
  ratios: the triangle with ratios `2`, `3` and `1/6` admits a positive common equilibrium, while
  changing only the last reverse rate from `6` to `5` gives ratio `1/5` and destroys it.

Reference: R. Wegscheider, *Über simultane Gleichgewichte und die Beziehungen
zwischen Thermodynamik und Reaktionskinetik* (1901).
-/

@[expose] public section

namespace Chemlib.Kinetics.DetailedBalance

noncomputable section

open EquilibriumFromKinetics Matrix Thermodynamics
open scoped BigOperators

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (N : ReactionNetwork S C R) (k : R → RatePair)

/-- The linear map whose columns are the oriented reaction vectors. -/
abbrev stoichMap := ReactionNetwork.columnMap N.rxnVec

/-- Forward rate coefficient times the source monomial. -/
def forwardFlux (x : S → ℝ) (r : R) : ℝ :=
  (k r).kf * monomial (N.complexVec (N.source r)) x

/-- Reverse rate coefficient times the target monomial. -/
def reverseFlux (x : S → ℝ) (r : R) : ℝ :=
  (k r).kr * monomial (N.complexVec (N.target r)) x

/-- Strictly positive state with matched directional fluxes at each reaction. -/
def Balanced (x : S → ℝ) : Prop :=
  IsPos x ∧ ∀ r, forwardFlux N k x r = reverseFlux N k x r

/-- Species velocity induced by the signed net reaction fluxes. -/
def velocity (x : S → ℝ) : S → ℝ :=
  stoichMap N (forwardFlux N k x - reverseFlux N k x)

/-- Expand the paired labels into the two directed channels of the upstream
mass-action model, preserving the complexes and all parallel reactions. -/
def directedChannels : ReactionNetwork S C (R ⊕ R) where
  complexVec := N.complexVec
  source := Sum.elim N.source N.target
  target := Sum.elim N.target N.source

/-- Rate assignment on separate copies of forward and reverse reactions. -/
def directedRates : Rates (R ⊕ R) := Sum.elim (fun r => (k r).kf) (fun r => (k r).kr)

theorem balanced_iff_directedChannels (x : S → ℝ) :
    Balanced N k x ↔ (directedChannels N).IsChannelDetailedBalanced Sum.swap
        (directedRates k) x := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, (fun r => by cases r <;> rfl), ?_⟩
    rintro (r | r)
    · exact ⟨rfl, rfl, h r⟩
    · exact ⟨rfl, rfl, (h r).symm⟩
  · rintro ⟨hp, _, h⟩
    exact ⟨hp, fun r => (h (.inl r)).2.2⟩

theorem velocity_eq_massActionVF (x : S → ℝ) :
    velocity N k x = (directedChannels N).massActionVF (directedRates k) x := by
  rw [ReactionNetwork.massActionVF_eq_sum, Fintype.sum_sum_type]
  change (∑ r, (forwardFlux N k x r - reverseFlux N k x r) • N.rxnVec r) = _
  simp only [sub_smul, Finset.sum_sub_distrib]
  have hr (r : R) : (directedChannels N).rxnVec (.inr r) = -N.rxnVec r := by
    funext i
    exact (neg_sub _ _).symm
  simp only [hr, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

/-- Natural logarithm of a reaction equilibrium constant. -/
def logConstant (r : R) : ℝ := Real.log (equilibriumConstant (k r))

/-- Log equilibrium constants annihilate every stoichiometric cycle. -/
def LogCycleCondition : Prop :=
  ∀ v ∈ LinearMap.ker (stoichMap N), dotProduct (logConstant k) v = 0

/-- Equilibrium constants raised to cycle coefficients have product one. -/
def ProductCycleCondition : Prop :=
  ∀ v ∈ LinearMap.ker (stoichMap N), ∏ r, equilibriumConstant (k r) ^ v r = 1

omit [DecidableEq S] in
private theorem monomial_pos {x : S → ℝ} (hx : IsPos x) (y : S → ℕ) :
    0 < monomial y x := Finset.prod_pos fun i _ => pow_pos (hx i) _

private theorem log_quotient {x : S → ℝ} (hx : IsPos x) (r : R) :
    Real.log (ChemicalPotential.reactionQuotientNatRatio x
      (N.complexVec (N.target r)) (N.complexVec (N.source r))) =
      dotProduct (Real.log ∘ x) (N.rxnVec r) := by
  rw [ChemicalPotential.log_reactionQuotientNatRatio _ _ _ hx]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype R] [DecidableEq R] in
private theorem constant_pos (r : R) : 0 < equilibriumConstant (k r) :=
  div_pos (k r).forward_pos (k r).reverse_pos

/-- In logarithmic concentration coordinates the balance equations are linear. -/
theorem balanced_iff_log {x : S → ℝ} (hx : IsPos x) :
    Balanced N k x ↔ ∀ r, logConstant k r = dotProduct (Real.log ∘ x) (N.rxnVec r) := by
  have step r := detailed_balance_iff_quotient (k r)
    (N.complexVec (N.source r)) (N.complexVec (N.target r)) hx
  constructor
  · intro h r
    rw [← log_quotient N hx, (step r).mp (h.2 r)]
    rfl
  · refine fun h => ⟨hx, fun r => (step r).mpr ?_⟩
    apply Real.log_injOn_pos (div_pos (monomial_pos hx _) (monomial_pos hx _)) (constant_pos k r)
    exact (log_quotient N hx r).trans (h r).symm

private theorem dot_stoich (u : S → ℝ) (v : R → ℝ) :
    dotProduct u (stoichMap N v) = ∑ r, v r * dotProduct u (N.rxnVec r) := by
  change dotProduct u (∑ r, v r • N.rxnVec r) = _
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- Coordinate form of the Fredholm alternative. A functional annihilating
the kernel is the pullback of a species functional by the stoichiometric map. -/
theorem logCycle_iff_potential :
    LogCycleCondition N k ↔ ∃ u : S → ℝ, ∀ r, logConstant k r = dotProduct u (N.rxnVec r) := by
  constructor
  · intro h
    have hm : dotProductEquiv ℝ R (logConstant k) ∈
        (LinearMap.ker (stoichMap N)).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr h
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hm
    obtain ⟨f, hf⟩ := hm
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ S).surjective f
    refine ⟨u, fun r => ?_⟩
    have he := DFunLike.congr_fun hf (Pi.single r 1)
    change dotProduct u (stoichMap N (Pi.single r 1)) = dotProduct (logConstant k) _ at he
    simpa only [stoichMap, ReactionNetwork.columnMap_single, dotProduct_single_one] using he.symm
  · rintro ⟨u, hu⟩ v hv
    change stoichMap N v = 0 at hv
    simpa only [dotProduct, hu, mul_comm] using
      (dot_stoich N u v).symm.trans (by rw [hv, dotProduct_zero])

/-- Reaction data admit species potentials exactly when all cycle sums vanish. -/
theorem logCycle_iff_potential_matrix {I J : Type*} [Fintype I] [Fintype J]
    (A : J → I → ℝ) (g : J → ℝ) :
    (∃ μ : I → ℝ, ∀ j, g j = ∑ i, A j i * μ i) ↔
      ∀ w : J → ℝ, (∀ i, ∑ j, w j * A j i = 0) → ∑ j, w j * g j = 0 := by
  classical
  constructor
  · rintro ⟨μ, hμ⟩ w hw
    simp only [hμ, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hw, zero_mul, Finset.sum_const_zero]
  · intro h
    have hg : dotProductEquiv ℝ J g ∈ (ReactionNetwork.columnMap A).ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro w hw
      change g ⬝ᵥ w = 0
      rw [dotProduct_comm]
      apply h w
      change (∑ j, w j • A j) = 0 at hw
      intro i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hw i
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hg
    obtain ⟨f, hf⟩ := hg
    obtain ⟨μ, rfl⟩ := (dotProductEquiv ℝ I).surjective f
    refine ⟨μ, fun j => ?_⟩
    have he := LinearMap.congr_fun hf (Pi.single j 1)
    change μ ⬝ᵥ ReactionNetwork.columnMap A (Pi.single j 1) = g ⬝ᵥ Pi.single j 1 at he
    rw [ReactionNetwork.columnMap_single, dotProduct_single_one, dotProduct_comm] at he
    exact he.symm

/-- Along a weighted reaction path, the log rate ratio depends only on net conversion. -/
theorem channelDetailedBalance_logRatio_sum {rev : R → R} {k : Rates R} {x : S → ℝ}
    (h : N.IsChannelDetailedBalanced rev k x) (hk : PosRates k) (w : R → ℝ) :
    ∑ r, w r * Real.log (k r / k (rev r)) =
      dotProduct (Real.log ∘ x) (∑ r, w r • N.rxnVec r) := by
  let pairs : R → RatePair := fun r => ⟨k r, k (rev r), hk r, hk (rev r)⟩
  have hb : Balanced N pairs x := ⟨h.1, fun r => (h.2.2 r).2.2⟩
  change ∑ r, w r * logConstant pairs r = dotProduct _ (stoichMap N w)
  rw [dot_stoich]
  exact Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ((balanced_iff_log N pairs h.1).mp hb r)

/-- A balanced cycle has zero weighted sum of log forward-to-reverse rate ratios. -/
theorem channelDetailedBalance_cycle_product {rev : R → R} {k : Rates R} {x : S → ℝ}
    (h : N.IsChannelDetailedBalanced rev k x) (hk : PosRates k) (w : R → ℝ)
    (hw : ∑ r, w r • N.rxnVec r = 0) :
    ∑ r, w r * Real.log (k r / k (rev r)) = 0 := by
  rw [channelDetailedBalance_logRatio_sum N h hk w, hw, dotProduct_zero]

theorem logCycle_iff_productCycle : LogCycleCondition N k ↔ ProductCycleCondition N k := by
  have eqn (v : R → ℝ) : Real.log (∏ r, equilibriumConstant (k r) ^ v r) =
      dotProduct (logConstant k) v := by
    rw [Real.log_prod (fun r _ => (Real.rpow_pos_of_pos (constant_pos k r) _).ne')]
    simp only [Real.log_rpow (constant_pos k _), dotProduct, logConstant, mul_comm]
  constructor
  · intro h v hv
    exact Real.eq_one_of_pos_of_log_eq_zero
      (Finset.prod_pos fun r _ =>
          Real.rpow_pos_of_pos (constant_pos k r) _) ((eqn v).trans (h v hv))
  · intro h v hv
    rw [← eqn, h v hv, Real.log_one]

/-- Wegscheider's criterion for all real reaction cycles, including fractional
and negative cycle coefficients. -/
theorem exists_balanced_iff_productCycle :
    (∃ x, Balanced N k x) ↔ ProductCycleCondition N k := by
  rw [← logCycle_iff_productCycle, logCycle_iff_potential]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (balanced_iff_log N k hx.1).mp hx⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun i => Real.exp (u i), (balanced_iff_log N k (fun i => Real.exp_pos _)).mpr ?_⟩
    simpa [Function.comp_def] using hu

/-- The potential has energy units: each reaction's standard Gibbs energy
is the stoichiometric sum of its species standard chemical potentials. -/
theorem productCycle_iff_chemicalPotential {gas temp : ℝ} (hg : 0 < gas) (ht : 0 < temp) :
    ProductCycleCondition N k ↔ ∃ mu : S → ℝ, ∀ r,
      logConstant k r = -(1 / (gas * temp)) * dotProduct mu (N.rxnVec r) := by
  rw [← logCycle_iff_productCycle, logCycle_iff_potential]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(-(gas * temp)) • u, fun r => ?_⟩
    rw [hu, smul_dotProduct, smul_eq_mul]
    field_simp [hg.ne', ht.ne']
  · rintro ⟨mu, hm⟩
    exact ⟨(-(1 / (gas * temp))) • mu, fun r => by rw [hm, smul_dotProduct, smul_eq_mul]⟩

/-- Horn–Jackson free energy relative to the reference composition. -/
def freeEnergy (ref x : S → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / ref i) - x i + ref i)

omit [DecidableEq S] in
theorem freeEnergy_nonneg {ref x : S → ℝ} (hr : IsPos ref) (hx : IsPos x) :
    0 ≤ freeEnergy ref x := by
  apply Finset.sum_nonneg
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos (hx i) (hr i))) (hx i).le
  rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ (hx i).ne'] at h
  linarith

/-- Entropy production in dimensionless units, summed over reversible channels. -/
def dissipation (x : S → ℝ) : ℝ :=
  ∑ r, (forwardFlux N k x r - reverseFlux N k x r) *
    (Real.log (forwardFlux N k x r) - Real.log (reverseFlux N k x r))

private theorem flux_pos {x : S → ℝ} (hx : IsPos x) (r : R) :
    0 < forwardFlux N k x r ∧ 0 < reverseFlux N k x r :=
  ⟨mul_pos (k r).forward_pos (monomial_pos hx _), mul_pos (k r).reverse_pos (monomial_pos hx _)⟩

private theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) ∧
      ((a - b) * (Real.log a - Real.log b) = 0 ↔ a = b) := by
  have same := Real.strictMonoOn_log
  rcases lt_trichotomy a b with h | rfl | h
  · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (same ha hb h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne⟩
  · simp
  · have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (same hb ha h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne'⟩

theorem dissipation_nonneg {x : S → ℝ} (hx : IsPos x) : 0 ≤ dissipation N k x :=
  Finset.sum_nonneg fun r _ => (log_gap (flux_pos N k hx r).1 (flux_pos N k hx r).2).1

theorem dissipation_eq_zero_iff {x : S → ℝ} (hx : IsPos x) :
    dissipation N k x = 0 ↔ Balanced N k x := by
  rw [dissipation, Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => (log_gap (flux_pos N k hx r).1 (flux_pos N k hx r).2).1)]
  simp only [Finset.mem_univ, forall_const,
    (log_gap (flux_pos N k hx _).1 (flux_pos N k hx _).2).2, Balanced, hx, true_and]

private theorem affinity {ref x : S → ℝ} (hr : Balanced N k ref) (hx : IsPos x) (r : R) :
    dotProduct ((Real.log ∘ x) - (Real.log ∘ ref)) (N.rxnVec r) =
      Real.log (reverseFlux N k x r) - Real.log (forwardFlux N k x r) := by
  rw [sub_dotProduct, ← (balanced_iff_log N k hr.1).mp hr r, ← log_quotient N hx]
  change Real.log (monomial (N.complexVec (N.target r)) x /
    monomial (N.complexVec (N.source r)) x) - logConstant k r = _
  rw [Real.log_div (monomial_pos hx _).ne' (monomial_pos hx _).ne',
    logConstant, equilibriumConstant, Real.log_div (k r).forward_pos.ne' (k r).reverse_pos.ne',
    reverseFlux, forwardFlux, Real.log_mul (k r).reverse_pos.ne' (monomial_pos hx _).ne',
    Real.log_mul (k r).forward_pos.ne' (monomial_pos hx _).ne']
  ring

private theorem dissipation_identity {ref x : S → ℝ} (hr : Balanced N k ref) (hx : IsPos x) :
    dotProduct ((Real.log ∘ x) - (Real.log ∘ ref)) (velocity N k x) = -dissipation N k x := by
  rw [velocity, dot_stoich, dissipation, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => by rw [affinity N k hr hx]; dsimp; ring

/-- The free-energy derivative along the reversible mass-action equation equals
minus entropy production, including at stationary points. -/
theorem freeEnergy_hasDerivAt {ref : S → ℝ} (hr : Balanced N k ref) {x : ℝ → S → ℝ} {t : ℝ}
    (hx : IsPos (x t)) (ode : ∀ i, HasDerivAt (fun s => x s i) (velocity N k (x t) i) t) :
    HasDerivAt (fun s => freeEnergy ref (x s)) (-dissipation N k (x t)) t := by
  rw [← dissipation_identity N k hr hx]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (((ode i).mul (((ode i).div_const (ref i)).log (div_pos (hx i) (hr.1 i)).ne')).sub
    (ode i)).add_const (ref i)
  apply hd.congr_deriv
  dsimp
  rw [Real.log_div (hx i).ne' (hr.1 i).ne']
  field_simp [(hx i).ne', (hr.1 i).ne']
  ring

theorem freeEnergy_deriv_neg {ref : S → ℝ} (hr : Balanced N k ref) {x : ℝ → S → ℝ} {t : ℝ}
    (hx : IsPos (x t)) (ode : ∀ i, HasDerivAt (fun s => x s i) (velocity N k (x t) i) t)
    (hne : ¬ Balanced N k (x t)) : deriv (fun s => freeEnergy ref (x s)) t < 0 := by
  rw [(freeEnergy_hasDerivAt N k hr hx ode).deriv]
  exact neg_neg_of_pos (lt_of_le_of_ne (dissipation_nonneg N k hx)
    (Ne.symm (fun h => hne ((dissipation_eq_zero_iff N k hx).mp h))))

/-- At a positive steady state every channel balances separately. -/
theorem steady_iff_balanced {ref x : S → ℝ} (hr : Balanced N k ref) (hx : IsPos x) :
    velocity N k x = 0 ↔ Balanced N k x := by
  constructor
  · intro hz
    have h := dissipation_identity N k hr hx
    rw [hz, dotProduct_zero] at h
    exact (dissipation_eq_zero_iff N k hx).mp (by linarith)
  · intro h
    have he := funext h.2
    simp [velocity, he]

/-- Stoichiometrically compatible positive balanced states have the same
concentrations, by strict monotonicity of the logarithm in every coordinate. -/
theorem balanced_unique {base x y : S → ℝ} (cx : N.PosCompatClass base x)
    (cy : N.PosCompatClass base y) (bx : Balanced N k x) (by' : Balanced N k y) : x = y := by
  let u := (Real.log ∘ x) - (Real.log ∘ y)
  have hperp : N.stoichSubspace ≤ LinearMap.ker (dotProductEquiv ℝ S u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    change dotProduct ((Real.log ∘ x) - (Real.log ∘ y)) (N.rxnVec r) = 0
    rw [sub_dotProduct, ← (balanced_iff_log N k bx.1).mp bx r,
      ← (balanced_iff_log N k by'.1).mp by' r, sub_self]
  have hd : x - y ∈ N.stoichSubspace := by
    simpa only [sub_sub_sub_cancel_right] using N.stoichSubspace.sub_mem cx.2 cy.2
  have hz : ∑ i, (x i - y i) * (Real.log (x i) - Real.log (y i)) = 0 := by
    change dotProduct (x - y) u = 0
    rw [dotProduct_comm]
    exact hperp hd
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (log_gap (bx.1 i) (by'.1 i)).1)).mp hz
  exact funext fun i => (log_gap (bx.1 i) (by'.1 i)).2.mp (each i (Finset.mem_univ _))

theorem steady_unique {ref base x y : S → ℝ} (hr : Balanced N k ref)
    (cx : N.PosCompatClass base x) (cy : N.PosCompatClass base y)
    (sx : velocity N k x = 0) (sy : velocity N k y = 0) : x = y :=
  balanced_unique N k cx cy ((steady_iff_balanced N k hr cx.1).mp sx)
    ((steady_iff_balanced N k hr cy.1).mp sy)

/-- A, B, C are singleton complexes; the three channel orientations are
A to B, B to C and C to A, respectively. -/
def triangle : ReactionNetwork (Fin 3) (Fin 3) (Fin 3) where
  complexVec j i := if i = j then 1 else 0
  source := id
  target := ![1, 2, 0]

private theorem triangle_monomial (x : Fin 3 → ℝ) (j : Fin 3) :
    monomial (triangle.complexVec j) x = x j := by
  simp [monomial, triangle, apply_ite]

private theorem triangle_balance (rates : Fin 3 → RatePair) (x : Fin 3 → ℝ) :
    Balanced triangle rates x ↔ IsPos x ∧
      (rates 0).kf * x 0 = (rates 0).kr * x 1 ∧
      (rates 1).kf * x 1 = (rates 1).kr * x 2 ∧
      (rates 2).kf * x 2 = (rates 2).kr * x 0 := by
  simp only [Balanced, forwardFlux, reverseFlux, triangle_monomial,
      Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

/-- On the actual triangle network the full set of real cycle conditions
reduces to one equality of products of rate coefficients. -/
theorem triangle_product_iff (rates : Fin 3 → RatePair) :
    ProductCycleCondition triangle rates ↔
      (rates 0).kf * (rates 1).kf * (rates 2).kf = (rates 0).kr * (rates 1).kr * (rates 2).kr := by
  rw [← exists_balanced_iff_productCycle, ← triangle_detailed_balance_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, h⟩ := (triangle_balance rates x).mp hx
    exact ⟨_, _, _, hp 0, hp 1, hp 2, h⟩
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    refine ⟨![a, b, c], (triangle_balance rates _).mpr ⟨?_, h⟩⟩
    intro i
    fin_cases i <;> assumption

/-- In the unimolecular specialization the same coefficients define the
off-diagonal entries of the continuous-time Markov generator. -/
def triangleGenerator (rates : Fin 3 → RatePair) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-((rates 0).kf + (rates 2).kr), (rates 0).kf, (rates 2).kr;
     (rates 0).kr, -((rates 1).kf + (rates 0).kr), (rates 1).kf;
     (rates 2).kf, (rates 1).kr, -((rates 2).kf + (rates 1).kr)]

/-- The chemical cycle condition implies equality of the forward and reverse
walk weights for every closed walk of this unimolecular generator. -/
theorem triangle_closed_walks (rates : Fin 3 → RatePair)
    (h : ProductCycleCondition triangle rates) :
    Dynamics.DetailedBalance.CycleCriterion (triangleGenerator rates) := by
  obtain ⟨x, hx⟩ := (exists_balanced_iff_productCycle triangle rates).mpr h
  obtain ⟨hp, hab, hbc, hca⟩ := (triangle_balance rates x).mp hx
  apply Dynamics.DetailedBalance.detailedBalance_cycleCriterion hp
  intro i j
  rw [mul_comm (x i), mul_comm (x j)]
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm

/-- The last reverse rate varies while the other five rates stay fixed. -/
def triangleRates (q : ℝ) (hq : 0 < q) : Fin 3 → RatePair :=
  ![⟨2, 1, by norm_num, by norm_num⟩, ⟨3, 1, by norm_num, by norm_num⟩, ⟨1, q, by norm_num, hq⟩]

/-- The three ratios 2, 3 and 1/6 yield a positive common equilibrium. -/
theorem triangle_consistent : ∃ x, Balanced triangle (triangleRates 6 (by norm_num)) x := by
  rw [exists_balanced_iff_productCycle, triangle_product_iff]
  norm_num [triangleRates]

/-- Changing only the last reverse rate from 6 to 5 destroys detailed balance. -/
theorem triangle_inconsistent : ¬ ∃ x, Balanced triangle (triangleRates 5 (by norm_num)) x := by
  rw [exists_balanced_iff_productCycle, triangle_product_iff]
  norm_num [triangleRates]

open Chemlib.Foundations StoichiometricSystem

/-- Every conserved weight of the directed mechanism annihilates its paired velocity. -/
theorem velocity_conserved {w : S → ℝ}
    (hw : w ∈ Stoichiometry.conservationSubspace
      (Stoichiometry.castReal (StoichiometryBridge.netStoichMatrix (directedChannels N))))
    (x : S → ℝ) : dotProduct w (velocity N k x) = 0 := by
  rw [velocity_eq_massActionVF, ← change_massAction]
  exact StoichiometricSystem.conserved (KineticStoich.mk (directedChannels N)) hw _

/-- Detailed balance cancels every channel before the species projection. -/
@[chemlib_simp] theorem Balanced.velocity_eq_zero {x : S → ℝ} (h : Balanced N k x) :
    velocity N k x = 0 := by
  rw [velocity, funext h.2, sub_self, map_zero]

open Units QuantityBridge

omit [Fintype R] [DecidableEq R] in
/-- The log constant compares frequencies measured in a common system of units. -/
theorem logConstant_in_units (u : UnitSystems.UnitScale) (r : R) :
    logConstant k r = Real.log
      (UnitSystems.toUnits u (⟨(k r).kf⟩ : Quantity Frequency) /
        UnitSystems.toUnits u (⟨(k r).kr⟩ : Quantity Frequency)) :=
  congrArg Real.log (equilibriumConstant_in_units (k r) u)

/-- A positive network state is balanced precisely when each channel has zero affinity. -/
theorem balanced_iff_zero_affinities {x : S → ℝ} (hx : IsPos x) :
    Balanced N k x ↔ ∀ r, ReversibleInterface.affinity (k r)
      (monomial (N.complexVec (N.source r)) x, monomial (N.complexVec (N.target r)) x) = 0 := by
  rw [Balanced, and_iff_right hx]
  apply forall_congr'
  intro r
  rw [← ReversibleInterface.netFlux_eq_zero_iff (k r)
    (monomial (N.complexVec (N.source r)) x, monomial (N.complexVec (N.target r)) x)
    (And.intro (monomial_pos hx _) (monomial_pos hx _)),
    ReversibleInterface.netFlux, sub_eq_zero]
  rfl

end
end Chemlib.Kinetics.DetailedBalance

noncomputable section

namespace Chemlib.Kinetics

open ReactionNetworkSystem

/-- One orientation per reversible pair, including parallel pairs. -/
structure PairedReversibleNetwork (S : Type*) [Fintype S] [DecidableEq S] (c r : ℕ) where
  /-- Labelled complexes and chosen orientations. -/
  G : ReactionNetwork S (Fin c) (Fin r)
  /-- Forward and reverse coefficients. -/
  k : Fin r → EquilibriumFromKinetics.RatePair

open DetailedBalance

variable {S : Type*} [Fintype S] [DecidableEq S] {c r : ℕ}

instance : ReactionNetworkSystem (PairedReversibleNetwork S c r) S where
  complexCount _ := c
  reactionCount _ := r + r
  toNetwork n :=
    { complexVec := n.G.complexVec
      source := (directedChannels n.G).source ∘ finSumFinEquiv.symm
      target := (directedChannels n.G).target ∘ finSumFinEquiv.symm }
  rateConst n := directedRates n.k ∘ finSumFinEquiv.symm
  rateConst_pos n i := by
    change 0 < directedRates n.k (finSumFinEquiv.symm i)
    cases finSumFinEquiv.symm i with
    | inl j => exact (n.k j).forward_pos
    | inr j => exact (n.k j).reverse_pos

variable (n : PairedReversibleNetwork S c r)

/-- Reindexing preserves the signed velocity of the paired mechanism. -/
theorem PairedReversibleNetwork.flux (x : S → ℝ) :
    netFlux n x = velocity n.G n.k x := by
  rw [netFlux_eq_sum, velocity_eq_massActionVF, ReactionNetwork.massActionVF_eq_sum]
  exact Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)

/-- With a detailed-balanced reference, positive stationary states balance every pair. -/
theorem PairedReversibleNetwork.steady {ref x : S → ℝ} (h : Balanced n.G n.k ref)
    (hx : IsPos x) : netFlux n x = 0 ↔ Balanced n.G n.k x := by
  rw [n.flux, steady_iff_balanced n.G n.k h hx]

end Chemlib.Kinetics

end

noncomputable section

namespace Chemlib.Kinetics

namespace ReactionNetworkSystem

variable {N S : Type*} [Fintype S] [DecidableEq S]

/-- A paired network restricted to its forward labels. -/
def forwardSystem {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) : RatedNetwork S c r :=
  ⟨G, fun j => (k j).kf, fun j => (k j).forward_pos⟩

/-- Forward channels agree with the detailed balance representation. -/
theorem forward_flux {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) (x : S → ℝ) (j : Fin r) :
    massActionFlux (forwardSystem G k) x j = DetailedBalance.forwardFlux G k x j := rfl

/-- Detailed balance compares the forward realization with every reverse channel. -/
theorem paired_balance {c r : ℕ} (G : ReactionNetwork S (Fin c) (Fin r))
    (k : Fin r → EquilibriumFromKinetics.RatePair) (x : S → ℝ) :
    DetailedBalance.Balanced G k x ↔ IsPos x ∧
      ∀ j : Fin r, massActionFlux (forwardSystem G k) x j =
        DetailedBalance.reverseFlux G k x j := Iff.rfl

end ReactionNetworkSystem

end Chemlib.Kinetics

end
