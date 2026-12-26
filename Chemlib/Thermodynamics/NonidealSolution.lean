/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Thermodynamics.GibbsDuhem
public import Chemlib.Thermodynamics.ActivityCoefficients
public import Chemlib.Thermodynamics.IdealSolutionMixing
public import Chemlib.Thermodynamics.ChemicalPotential
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.Units

/-!
# Gibbs energy and nonideal mixtures

## Physical scope

The general Gibbs differential allows temperature and pressure to vary. Extensivity scales
only the amounts. The solution model below is isothermal and isobaric on the interior of
the positive orthant, with a common standard state for activities and chemical potentials.
An arbitrary externally supplied family of activity coefficients need not integrate to an
excess Gibbs potential. The fit and differentiability hypotheses specify that compatibility.
-/

@[expose] public section

namespace Chemlib.Thermodynamics.NonidealSolution

open Filter
open scoped Topology
open IdealSolutionMixing ActivityCoefficients ChemicalPotential

noncomputable section

/-- Temperature, pressure and the amounts of the species. -/
abbrev GibbsState (ι : Type*) := ℝ × ℝ × (ι → ℝ)

section Gibbs

variable {ι : Type*} [Fintype ι] (G : GibbsState ι → ℝ)

/-- Negative temperature partial at fixed pressure and amounts. -/
def entropy (x : GibbsState ι) : ℝ := -fderiv ℝ G x (1, 0, 0)

/-- Pressure partial at fixed temperature and amounts. -/
def volume (x : GibbsState ι) : ℝ := fderiv ℝ G x (0, 1, 0)

variable [DecidableEq ι]

/-- Gibbs energy partial with respect to a single component amount. -/
def partialMolar (x : GibbsState ι) (i : ι) : ℝ :=
  fderiv ℝ G x (0, 0, Pi.single i 1)

/-- Coordinate expansion of the Gibbs differential at a state. -/
theorem gibbsDifferential (x v : GibbsState ι) :
    fderiv ℝ G x v = -entropy G x * v.1 + volume G x * v.2.1 +
      ∑ i, partialMolar G x i * v.2.2 i := by
  rw [GibbsDuhem.internalEnergy_fderiv_apply, GibbsDuhem.intensiveResidual_apply]
  simp [GibbsDuhem.intensiveVariables, entropy, volume, partialMolar, sub_eq_add_neg]

/-- Homogeneity on the amount ray through a state, holding temperature and pressure fixed. -/
def ExtensiveAt (x : GibbsState ι) : Prop :=
  ∀ a : ℝ, 0 < a → G (x.1, x.2.1, a • x.2.2) = a * G x

/-- The amount ray has zero temperature and pressure increments, so only μ contributes. -/
theorem gibbsEuler {x : GibbsState ι} (hd : DifferentiableAt ℝ G x)
    (he : ExtensiveAt G x) :
    G x = ∑ i, x.2.2 i * partialMolar G x i := by
  have hn : HasDerivAt (fun a : ℝ => a • x.2.2) x.2.2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x.2.2
  have hray := (hasDerivAt_const (1 : ℝ) x.1).prodMk
    ((hasDerivAt_const (1 : ℝ) x.2.1).prodMk hn)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hray (by simp)
  have heq : (fun a => a * G x) =ᶠ[𝓝 (1 : ℝ)]
      G ∘ (fun a => (x.1, x.2.1, a • x.2.2)) :=
    (eventually_gt_nhds zero_lt_one).mono fun a ha => (he a ha).symm
  have h := ((hasDerivAt_id (1 : ℝ)).mul_const (G x)).unique (hc.congr_of_eventuallyEq heq)
  rw [gibbsDifferential] at h
  simpa [mul_comm] using h

/-- Differentiate the amount Euler identity along a path in (T,p,n). Only local validity of
the identity and pathwise differentiability of the partial molar potentials are needed. -/
theorem gibbsDuhem {x : ℝ → GibbsState ι} {t : ℝ} {v : GibbsState ι} {dμ : ι → ℝ}
    (hlocal : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ G (x s) ∧ ExtensiveAt G (x s))
    (hx : HasDerivAt x v t) (hμ : HasDerivAt (partialMolar G ∘ x) dμ t) :
    ∑ i, (x t).2.2 i * dμ i = -entropy G (x t) * v.1 + volume G (x t) * v.2.1 := by
  have hn : HasDerivAt (fun s => (x s).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t hx)
  have he : G ∘ x =ᶠ[𝓝 t] fun s => ∑ i, (x s).2.2 i * partialMolar G (x s) i :=
    hlocal.mono fun _ hs => gibbsEuler G hs.1 hs.2
  have hp := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((hasDerivAt_pi.mp hn) i).mul ((hasDerivAt_pi.mp hμ) i)).congr_of_eventuallyEq he
  have h := hp.unique (hlocal.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt t hx)
  rw [gibbsDifferential, Finset.sum_add_distrib] at h
  simp only [Function.comp_apply, mul_comm (v.2.2 _)] at h
  rw [add_comm] at h
  exact add_right_cancel h

end Gibbs

variable {k : ℕ} {G : Amounts k → ℝ} {γ : Amounts k → Fin k → ℝ}
  {x : Amounts k} {R T : ℝ}

/-- Recover the positive fugacities behind the activity γᵢxᵢ in a fitted model. -/
theorem activity_eq_fugacityRatio (hfit : FitsExcess G (R * T) γ x) (i : Fin k) :
    ∃ f fRef : ℝ, 0 < f ∧ 0 < fRef ∧ γ x i * moleFraction x i = f / fRef := by
  obtain ⟨_, f, fRef, hf, hr, hx, _, hc, _⟩ := hfit i
  exact ⟨f, fRef, hf, hr, by rw [hc]; exact (activity_factorization hx).symm⟩

/-- The fitted fugacity law adds exactly the partial molar excess to the ideal potential. -/
theorem chemicalPotential_eq_ideal_add_excess (μ₀ : Amounts k)
    (hfit : FitsExcess G (R * T) γ x) (i : Fin k) :
    chemicalPotential (μ₀ i) R T (γ x i * moleFraction x i) =
      idealChemicalPotential R T μ₀ x i + partialExcess G x i := by
  obtain ⟨μ, f, fRef, hf, hr, hx, hd, hc, hp⟩ := hfit i
  rw [hc, ← activity_factorization hx, hp, chemicalPotential_activity hd hf hr]
  unfold idealChemicalPotential chemicalPotential
  ring

/-- At fixed T and p the ideal and fitted excess contributions together obey Gibbs–Duhem. -/
theorem gibbsDuhem_isothermal_isobaric (hk : 0 < k) (μ₀ : Amounts k)
    (M : ActivityCoefficients.ModelAssumptions G (posOrthant k) (R * T))
    (hfit : ∀ n ∈ posOrthant k, FitsExcess G (R * T) γ n)
    {n : ℝ → Amounts k} {t : ℝ} {v dlog : Amounts k}
    (ht : n t ∈ posOrthant k) (hn : HasDerivAt n v t)
    (hd : ∀ i, HasDerivAt (fun s => Real.log (γ (n s) i)) (dlog i) t) :
    ∑ i, n t i * (deriv (fun s => idealChemicalPotential R T μ₀ (n s) i) t +
      R * T * dlog i) = 0 := by
  have h := ActivityCoefficients.gibbsDuhem M hfit ht hn hd
  have hs : 0 < ∑ i, n t i := Finset.sum_pos (fun i _ => ht i)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simp only [moleFraction, div_mul_eq_mul_div, ← Finset.sum_div,
    div_eq_zero_iff, hs.ne', or_false] at h
  simp only [mul_add, Finset.sum_add_distrib,
    idealSolution_gibbsDuhem_isothermal_isobaric hk R T μ₀ ht hn, zero_add,
    mul_left_comm (n t _) (R * T), ← Finset.mul_sum, h, mul_zero]

/-- The unit Margules model realizes the decomposition throughout the binary interior,
with a strictly positive correction for at least one component at each state. -/
theorem margules_witness (μ₀ : Amounts 2) :
    ∃ γ : Amounts 2 → Fin 2 → ℝ, ∀ n ∈ posOrthant 2,
      (∀ i, chemicalPotential (μ₀ i) 1 1 (γ n i * moleFraction n i) =
        idealChemicalPotential 1 1 μ₀ n i +
          partialExcess (fun m => margulesEnergy 1 (m 0) (m 1)) n i) ∧
      ∃ i, idealChemicalPotential 1 1 μ₀ n i <
        chemicalPotential (μ₀ i) 1 1 (γ n i * moleFraction n i) := by
  obtain ⟨γ, hγ⟩ := fitsExcess_nonideal_witness
  refine ⟨γ, fun n hn => ?_⟩
  obtain ⟨hfit, i, hi⟩ := hγ n hn
  obtain ⟨M⟩ := modelAssumptions_nonempty
  have heq := chemicalPotential_eq_ideal_add_excess (R := 1) (T := 1) μ₀
    (by rw [one_mul]; exact hfit : FitsExcess _ (1 * 1) γ n)
  refine ⟨heq, i, ?_⟩
  rw [heq, (modelAssumptions_bridge M hn hfit).2.2 i, one_mul]
  exact lt_add_of_pos_right _ (Real.log_pos hi)

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Molar chemical potential evaluated at a positive dimensionless activity. -/
def activityPotential (θ : ThermalState) (μ : Quantity MolarEnergy) (a : PositiveActivity) :
    Quantity MolarEnergy :=
  let rt := (⟨θ.R⟩ : Quantity MolarEntropy) * (⟨θ.T⟩ : Quantity (base .temperature))
  μ + Quantity.cast (by dim_eq) (rt * Quantity.log ⟨a.a⟩)

/-- The reference contribution is additive in coherent units. -/
@[chemlib_simp] theorem activityPotential_value (θ : ThermalState) (μ : Quantity MolarEnergy)
    (a : PositiveActivity) :
    (activityPotential θ μ a).value = chemicalPotential μ.value θ.R θ.T a.a := rfl

/-- A fitted excess model supplies a positive activity and the corresponding potential
without an independent positivity assumption on the activity coefficient. -/
theorem fitted_activity_witness (θ : ThermalState) (μ₀ : Amounts k)
    (hfit : FitsExcess G (θ.R * θ.T) γ x) (i : Fin k) :
    ∃ a : PositiveActivity, a.a = γ x i * moleFraction x i ∧
      (activityPotential θ ⟨μ₀ i⟩ a).value =
        idealChemicalPotential θ.R θ.T μ₀ x i + partialExcess G x i := by
  obtain ⟨f, ref, hf, hr, he⟩ := activity_eq_fugacityRatio hfit i
  exact ⟨⟨_, he.symm ▸ div_pos hf hr⟩, rfl, chemicalPotential_eq_ideal_add_excess μ₀ hfit i⟩

end

end Chemlib.Thermodynamics.NonidealSolution

namespace Chemlib.Thermodynamics.NonidealSolution

open Chemlib.Foundations ActivityCoefficients IdealSolutionMixing ChemicalPotential

/-- A mixture with fitted activities admits a fugacity representation for every species. -/
theorem mixture_fugacity {M : Type*} {k : ℕ} [ChemicalMixture M (Fin k)] (m : M)
    {G : Amounts k → ℝ} {γ : Amounts k → Fin k → ℝ} {R T : ℝ}
    (fit : FitsExcess G (R * T) γ (ChemicalMixture.moles m))
    (ha : ∀ i, ChemicalMixture.activity m i =
      γ (ChemicalMixture.moles m) i * moleFraction (ChemicalMixture.moles m) i) (i : Fin k) :
    ∃ f r : ℝ, 0 < f ∧ 0 < r ∧ ChemicalMixture.activity m i = f / r := by
  rw [ha]
  exact activity_eq_fugacityRatio fit i

open Chemlib.Meta.MaxwellTactics

variable {G G₀ S S₀ V V₀ μ μ₀ : Potential} {t p n : ℝ}

/-- Subtracting the ideal reference leaves the partial excess volume. -/
theorem excess_volume (c : Gibbs G S V μ) (c₀ : Gibbs G₀ S₀ V₀ μ₀)
    (h : MixedPartials (yAmount G) p n t) (h₀ : MixedPartials (yAmount G₀) p n t) :
    dY μ t p n - dY μ₀ t p n = dN V t p n - dN V₀ t p n := by chemlib_maxwell

/-- The corresponding temperature difference has the opposite entropy sign. -/
theorem excess_entropy (c : Gibbs G S V μ) (c₀ : Gibbs G₀ S₀ V₀ μ₀)
    (h : MixedPartials (xAmount G) t n p) (h₀ : MixedPartials (xAmount G₀) t n p) :
    dX μ t p n - dX μ₀ t p n = dN S₀ t p n - dN S t p n := by chemlib_maxwell

end Chemlib.Thermodynamics.NonidealSolution
