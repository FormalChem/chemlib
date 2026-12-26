/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.StoichiometricSystemClass
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Thermodynamics.GibbsDuhem
public import Mathlib.Analysis.Calculus.Implicit

/-!
# Gibbs phase rule and local coexistence

## ModelAssumptions

- **Premise structure**: No `ModelAssumptions` structure; the data are a species type `ι`, a
  phase type `Phase`, a reaction type `R` and a stoichiometric matrix `S : Matrix ι R ℝ`, and
  regularity enters through the surjectivity hypotheses of the implicit-function statements.
- **Physical idealizations**: A phase state pairs temperature and pressure with a
  chemical-potential vector, and coexistence is the joint vanishing of the phase residuals and
  the reaction affinities.
- **Validity regime**: Finite index types, and a regular coexistence point where the joint
  linearization has full rank.
- **Failure modes**: At a critical or otherwise degenerate coexistence point the linearization
  drops rank, so the full-rank hypothesis of the implicit-function theorem fails and the
  degree-of-freedom count no longer guarantees a smooth family through that point. A rank
  deficiency is only the failure of that sufficient condition: it does not by itself exclude a
  smooth parametrization, as the single equation `x ^ 2 = 0` shows.
- **Regime-independent results**: `finrank_state`, `jointResidual_eq_zero_iff` and
  `finrank_affinitySpace` hold for every stoichiometric matrix and every phase count.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.GibbsPhaseRule

open GibbsDuhem Matrix Set Filter
open Chemlib.Foundations.Stoichiometry
open scoped Topology

noncomputable section

variable {ι Phase R : Type*} [Fintype ι]

theorem finrank_state (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (State ι) = Fintype.card ι + 2 := by
  simp [State, Module.finrank_prod]
  omega

/-- The attainable affinities, including when reactions are linearly dependent. -/
abbrev AffinitySpace (S : Matrix ι R ℝ) := LinearMap.range Sᵀ.mulVecLin

/-- Reaction affinities depend only on the chemical potentials. -/
def affinityResidual (S : Matrix ι R ℝ) : State ι →L[ℝ] AffinitySpace S :=
  Sᵀ.mulVecLin.rangeRestrict.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))

@[simp] theorem affinityResidual_apply (S : Matrix ι R ℝ) (z : State ι) :
    (affinityResidual S z : R → ℝ) = Sᵀ *ᵥ z.2.2 := rfl

/-- Combined phase and reaction-affinity residual. -/
def jointResidual (Φ : State ι → (Phase → ℝ)) (S : Matrix ι R ℝ)
    (z : State ι) : (Phase → ℝ) × AffinitySpace S :=
  (Φ z, affinityResidual S z)

theorem jointResidual_eq_zero_iff (Φ : State ι → (Phase → ℝ)) (S : Matrix ι R ℝ)
    (z : State ι) : jointResidual Φ S z = 0 ↔ Φ z = 0 ∧ Sᵀ *ᵥ z.2.2 = 0 := by
  change (Φ z, affinityResidual S z) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Subtype.ext_iff]
  rfl

/-- Each extensive phase state supplies one Gibbs–Duhem row on intensive increments. -/
def gibbsDuhemPhaseDeriv (x : Phase → State ι) : State ι →L[ℝ] (Phase → ℝ) :=
  ContinuousLinearMap.pi fun α => intensiveResidual (x α)

@[simp] theorem gibbsDuhemPhaseDeriv_apply (x : Phase → State ι) (z : State ι) (α : Phase) :
    gibbsDuhemPhaseDeriv x z α = intensiveResidual (x α) z := rfl

variable [Fintype Phase] [Fintype R]

theorem finrank_affinitySpace (S : Matrix ι R ℝ) :
    Module.finrank ℝ (AffinitySpace S) = S.rank :=
  S.rank_transpose

/-- Linearization of phase constraints paired with the affinity map. -/
def jointDeriv (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ) :
    State ι →L[ℝ] (Phase → ℝ) × AffinitySpace S :=
  DΦ.prod (affinityResidual S)

variable {Φ : State ι → (Phase → ℝ)} {DΦ : State ι →L[ℝ] (Phase → ℝ)} {z₀ : State ι}

omit [Fintype Phase] [Fintype R] in
theorem jointResidual_hasStrictFDerivAt [Finite Phase] [Finite R]
    (S : Matrix ι R ℝ) (hΦ : HasStrictFDerivAt Φ DΦ z₀) :
    HasStrictFDerivAt (jointResidual Φ S) (jointDeriv DΦ S) z₀ := by
  let := Fintype.ofFinite Phase
  let := Fintype.ofFinite R
  exact hΦ.prodMk (affinityResidual S).hasStrictFDerivAt

theorem finrank_jointResidual_codomain (Phase : Type*) [Fintype Phase] (S : Matrix ι R ℝ) :
    Module.finrank ℝ ((Phase → ℝ) × AffinitySpace S) = Fintype.card Phase + S.rank := by
  rw [Module.finrank_prod, Module.finrank_pi, finrank_affinitySpace]

omit [Fintype Phase] [Fintype R] in
/-- At a regular coexistence point, the implicit function parametrizes the whole nearby
zero set bijectively. Its derivative at zero is the inclusion of the tangent kernel. -/
theorem exists_local_coexistence_parametrization [Finite Phase] [Finite R] (S : Matrix ι R ℝ)
    (hΦ : HasStrictFDerivAt Φ DΦ z₀) (hzero : jointResidual Φ S z₀ = 0)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    ∃ (g : (jointDeriv DΦ S).ker → State ι) (U : Set (jointDeriv DΦ S).ker) (V : Set (State ι)),
      IsOpen U ∧ (0 : (jointDeriv DΦ S).ker) ∈ U ∧ IsOpen V ∧ z₀ ∈ V ∧ g 0 = z₀ ∧
      HasStrictFDerivAt g (jointDeriv DΦ S).ker.subtypeL 0 ∧
      BijOn g U (V ∩ {z | jointResidual Φ S z = 0}) := by
  let := Fintype.ofFinite Phase
  let := Fintype.ofFinite R
  let f := jointResidual Φ S
  let A := jointDeriv DΦ S
  have hf := jointResidual_hasStrictFDerivAt S hΦ
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let e := hf.implicitToOpenPartialHomeomorph f A hr
  let g := fun u : A.ker => e.symm (0, u)
  let U := (fun u : A.ker => ((0 : (Phase → ℝ) × AffinitySpace S), u)) ⁻¹' e.target
  have he₀ : e z₀ = (0, 0) := (hf.implicitToOpenPartialHomeomorph_self hr).trans (by rw [hzero])
  have hzV : z₀ ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  have fst (z : State ι) : (e z).1 = f z := hf.implicitToOpenPartialHomeomorph_fst hr z
  have hg : g 0 = z₀ := by simp only [g, ← he₀, e.left_inv hzV]
  refine ⟨g, U, e.source, e.open_target.preimage (continuous_const.prodMk continuous_id),
    show (0, 0) ∈ e.target by rw [← he₀]; exact e.map_source hzV, e.open_source, hzV, ?_, ?_, ?_⟩
  · exact hg
  · have hmem : ((0 : (Phase → ℝ) × AffinitySpace S), (0 : A.ker)) ∈ e.target := by
      rw [← he₀]
      exact e.map_source hzV
    have hcont : ContinuousAt g 0 :=
      (e.symm.continuousAt hmem).comp (continuousAt_const.prodMk_nhds continuousAt_id)
    have ht : Tendsto g (𝓝 0) (𝓝 z₀) := hg ▸ hcont.tendsto
    have hd : HasStrictFDerivAt (hf.implicitFunction f A hr 0) A.ker.subtypeL 0 := by
      simpa only [f, hzero] using hf.to_implicitFunction hr
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.eventually (hf.eq_implicitFunction hr),
      (e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem]
      with u hu htarget
    have he : e (g u) = (0, u) := e.right_inv htarget
    have h : hf.implicitFunction f A hr (f (g u)) (e (g u)).2 = g u := hu
    rw [← fst, he] at h
    exact h
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      exact ⟨e.map_target hu, (fst (g u)).symm.trans (congrArg Prod.fst (e.right_inv hu))⟩
    · intro u hu v hv huv
      have h : e.symm (0, u) = e.symm (0, v) := huv
      exact congrArg Prod.snd ((e.right_inv hu).symm.trans ((congrArg e h).trans (e.right_inv hv)))
    · rintro z ⟨hz, hzero'⟩
      have he : e z = (0, (e z).2) := Prod.ext ((fst z).trans hzero') rfl
      refine ⟨(e z).2, ?_, ?_⟩
      · change (0, (e z).2) ∈ e.target
        rw [← he]
        exact e.map_source hz
      · change e.symm (0, (e z).2) = z
        rw [← he, e.left_inv hz]

/-- Dimension of the kernel of the joint linearization. -/
def degreesOfFreedom (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ) : ℕ :=
  Module.finrank ℝ (jointDeriv DΦ S).ker

/-- Species count less the stoichiometric rank. -/
def independentComponents (S : Matrix ι R ℝ) : ℕ :=
  Fintype.card ι - S.rank

/-- Rank–nullity for the joint phase and reaction constraints at a regular point. -/
theorem gibbs_phase_rule_add (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    degreesOfFreedom DΦ S + Fintype.card Phase + S.rank = Fintype.card ι + 2 := by
  have h := (jointDeriv DΦ S).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_jointResidual_codomain,
    finrank_state] at h
  unfold degreesOfFreedom
  omega

theorem gibbs_phase_rule_components (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) :
    degreesOfFreedom DΦ S = (independentComponents S + 2) - Fintype.card Phase := by
  have h := gibbs_phase_rule_add DΦ S hsurj
  have hS := S.rank_le_card_height
  unfold independentComponents
  omega

theorem gibbs_phase_rule_nonreactive (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S)) (hS : S.rank = 0) :
    degreesOfFreedom DΦ S + Fintype.card Phase = Fintype.card ι + 2 := by
  simpa [hS] using gibbs_phase_rule_add DΦ S hsurj

theorem gibbs_phase_rule_triple_point (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : Matrix ι R ℝ)
    (hsurj : Function.Surjective (jointDeriv DΦ S))
    (hC : independentComponents S = 1) (hP : Fintype.card Phase = 3) :
    degreesOfFreedom DΦ S = 0 := by
  rw [gibbs_phase_rule_components DΦ S hsurj, hC, hP]

section IntegerStoichiometry

variable (DΦ : State ι →L[ℝ] (Phase → ℝ)) (S : StoichMatrix ι R)

theorem gibbs_phase_rule_add_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S))) :
    degreesOfFreedom DΦ (castReal S) + Fintype.card Phase + (castReal S).rank =
      Fintype.card ι + 2 :=
  gibbs_phase_rule_add DΦ (castReal S) hsurj

theorem gibbs_phase_rule_components_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S))) :
    degreesOfFreedom DΦ (castReal S) = (independentComponents
        (castReal S) + 2) - Fintype.card Phase :=
  gibbs_phase_rule_components DΦ (castReal S) hsurj

theorem gibbs_phase_rule_nonreactive_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S)))
    (hS : (castReal S).rank = 0) :
    degreesOfFreedom DΦ (castReal S) + Fintype.card Phase = Fintype.card ι + 2 :=
  gibbs_phase_rule_nonreactive DΦ (castReal S) hsurj hS

theorem gibbs_phase_rule_triple_point_int (hsurj : Function.Surjective (jointDeriv DΦ (castReal S)))
    (hC : independentComponents (castReal S) = 1) (hP : Fintype.card Phase = 3) :
    degreesOfFreedom DΦ (castReal S) = 0 :=
  gibbs_phase_rule_triple_point DΦ (castReal S) hsurj hC hP

/-- Component form with Gibbs–Duhem rows and integer stoichiometric coefficients. -/
theorem gibbs_phase_rule_gibbsDuhem_int (x : Phase → State ι)
    (hsurj : Function.Surjective (jointDeriv (gibbsDuhemPhaseDeriv x) (castReal S))) :
    degreesOfFreedom (gibbsDuhemPhaseDeriv x) (castReal S) =
      (independentComponents (castReal S) + 2) - Fintype.card Phase :=
  gibbs_phase_rule_components_int (gibbsDuhemPhaseDeriv x) S hsurj

end IntegerStoichiometry
end
namespace ThermoUnits

open Chemlib.Foundations Chemlib.Foundations.Units UnitSystems

/-- Pressure term of the molar Gibbs–Duhem constraint for one phase. -/
noncomputable def pressureTerm
    (volume : Quantity MolarVolume) (dp : Quantity Pressure) :
    Quantity MolarEnergy :=
  Quantity.cast (by dim_eq) (volume * dp)

/-- Evaluate the product in SI coordinates. -/
@[chemlib_simp] theorem pressureTerm_value
    (volume : Quantity MolarVolume) (dp : Quantity Pressure) :
    (pressureTerm volume dp).value = volume.value * dp.value := by
  unfold pressureTerm
  chemlib_units

/-- Both inputs may be read directly in the same coherent unit system. -/
@[chemlib_thermo_simp] theorem toUnits_pressureTerm (u : UnitScale)
    (volume : Quantity MolarVolume) (dp : Quantity Pressure) :
    toUnits u (pressureTerm volume dp) = toUnits u volume * toUnits u dp := by
  unfold pressureTerm
  chemlib_simp_all

/-- Recover the first coordinate when the second is physically positive. -/
theorem pressureTerm_recover
    (volume : Quantity MolarVolume) (dp : Quantity Pressure)
    (h : 0 < dp.value) :
    (pressureTerm volume dp).value / dp.value = volume.value := by
  rw [pressureTerm_value]
  have hn : dp.value ≠ 0 := by chemlib_pos
  apply (div_eq_iff hn).2
  chemlib_thermo

end ThermoUnits

end Chemlib.Thermodynamics.GibbsPhaseRule

namespace Chemlib.Thermodynamics.GibbsPhaseRule

open Chemlib.Foundations Stoichiometry GibbsDuhem

/-- The rank correction for a network depends only on its integer reaction columns. -/
theorem network_phase_count {M S R P : Type*} [Fintype S] [Fintype R] [Fintype P]
    [StoichiometricSystem M S R] (m : M) (D : State S →L[ℝ] (P → ℝ))
    (h : Function.Surjective (jointDeriv D (castReal (StoichiometricSystem.ν m)))) :
    let A := castReal (StoichiometricSystem.ν m)
    degreesOfFreedom D A + Fintype.card P + A.rank = Fintype.card S + 2 :=
  gibbs_phase_rule_add_int D _ h

open Chemlib.Meta.MaxwellTactics

variable {G S V μ : Potential} {t p n : ℝ}

/-- Jacobian of the entropy-volume coordinates in a Gibbs chart. -/
theorem entropy_volume_minor (c : Gibbs G S V μ) (h : MixedPartials G t p n) :
    jacobian (dX S t p n) (dY S t p n) (dX V t p n) (dY V t p n) =
      dX S t p n * dY V t p n + dX V t p n ^ 2 := by chemlib_maxwell

/-- The chemical row of a phase constraint pairs with the coexistence tangent. -/
theorem chemical_tangent (c : Gibbs G S V μ) (hx : MixedPartials (xAmount G) t n p)
    (hy : MixedPartials (yAmount G) p n t) (dt dp : ℝ) :
    dX μ t p n * dt + dY μ t p n * dp =
      dN V t p n * dp - dN S t p n * dt := by chemlib_maxwell

end Chemlib.Thermodynamics.GibbsPhaseRule
