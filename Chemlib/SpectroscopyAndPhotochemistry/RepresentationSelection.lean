/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Structure.PointGroupRepresentation
public import Chemlib.SpectroscopyAndPhotochemistry.SelectionRules
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Character

/-!
# Representation-theoretic selection rules

A dipole amplitude intertwines the tensor product of the polar-vector and initial
representations with the final representation. The character test counts the whole
space of such maps, including when the tensor product is reducible. Parity alone
can forbid a matrix element but cannot guarantee a nonzero intensity.
-/

@[expose] public section

noncomputable section

namespace Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection

open SelectionRules Chemlib.Structure.PointGroupOperations
open Chemlib.Structure.PointGroupRepresentation
open scoped TensorProduct Matrix

variable {G K V W : Type*} [Group G] [Field K] [AddCommGroup V] [AddCommGroup W]

section Parity

variable [Module K V] (I : CentralInvolution G) (ρ : Representation K G V)

private theorem commute_inversion (g : G) (v : V) :
    ρ I.inv (ρ g v) = ρ g (ρ I.inv v) := by
  change (ρ I.inv * ρ g) v = (ρ g * ρ I.inv) v
  rw [← map_mul, I.central, map_mul]

/-- The even eigenspace is stable under every group operation. -/
def geradeSubrep : Subrepresentation ρ where
  toSubmodule := geradeSubmodule I ρ
  apply_mem_toSubmodule g v hv := by
    simp only [geradeSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
      sub_eq_zero] at hv ⊢
    rw [commute_inversion, hv]

/-- The odd eigenspace is stable under every group operation. -/
def ungeradeSubrep : Subrepresentation ρ where
  toSubmodule := ungeradeSubmodule I ρ
  apply_mem_toSubmodule g v hv := by
    simp only [ungeradeSubmodule, LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self,
      add_eq_zero_iff_eq_neg] at hv ⊢
    rw [commute_inversion, hv, map_neg]

end Parity

/-- Schur's lemma forbids intertwiners between inequivalent irreducibles. -/
theorem forbidden_of_inequivalent [Module ℂ V] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    [ρ.IsIrreducible] [σ.IsIrreducible] [IsEmpty (ρ.Equiv σ)]
    (T : ρ.IntertwiningMap σ) : T = 0 :=
  Subsingleton.elim _ _

/-- In characteristic zero a vanishing character sum forces every intertwiner to vanish. -/
theorem intertwiningMap_eq_zero_of_char_sum_zero [CharZero K] [Fintype G]
    [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (h : ∑ g : G, σ.character g * ρ.character g⁻¹ = 0)
    (T : ρ.IntertwiningMap σ) : T = 0 := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := K) |>.mpr (Nat.card_pos (α := G)).ne')
  have e := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  rw [h, mul_zero] at e
  have hz : Module.finrank K (ρ.IntertwiningMap σ) = 0 := Nat.cast_eq_zero.mp e.symm
  have := Module.finrank_zero_iff.mp hz
  exact Subsingleton.elim _ _

section Cartesian

variable {H : Subgroup O3}

/-- Real polar vectors are odd under spatial inversion. -/
theorem cartesian_isOddState (I : CentralInvolution H) (hi : I.inv.val.val = inversion)
    (x : Vec3) : IsOddState I (cartesianRepReal H) x := by
  change I.inv.val.val *ᵥ x = -x
  rw [hi, inversion, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Complex polar amplitudes also change sign under inversion. -/
theorem cartesianComplex_isOddState (I : CentralInvolution H) (hi : I.inv.val.val = inversion)
    (x : Fin 3 → ℂ) : IsOddState I (cartesianRepComplex H) x := by
  change Complex.ofRealHom.mapMatrix I.inv.val.val *ᵥ x = -x
  rw [hi, inversion, map_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Real dipole selection by the Cartesian trace and the two state characters. -/
theorem dipole_transition_forbidden_of_char_sum_zero [Fintype H]
    [Module ℝ V] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ρ : Representation ℝ H V} {σ : Representation ℝ H W}
    (h : ∑ g : H, σ.character g * ((g⁻¹).val.val.trace * ρ.character g⁻¹) = 0)
    (T : ((cartesianRepReal H).tprod ρ).IntertwiningMap σ) : T = 0 := by
  apply intertwiningMap_eq_zero_of_char_sum_zero _ T
  simpa only [Representation.char_tensor, Pi.mul_apply, cartesianRepReal_character] using h

/-- Complex dipole selection with the real Cartesian trace embedded into ℂ. -/
theorem dipole_transition_forbidden_of_char_sum_zero_complex [Fintype H]
    [Module ℂ V] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ H V} {σ : Representation ℂ H W}
    (h : ∑ g : H, σ.character g * (((g⁻¹).val.val.trace : ℂ) * ρ.character g⁻¹) = 0)
    (T : ((cartesianRepComplex H).tprod ρ).IntertwiningMap σ) : T = 0 := by
  apply intertwiningMap_eq_zero_of_char_sum_zero _ T
  simpa only [Representation.char_tensor, Pi.mul_apply, cartesianRepComplex_character] using h

variable [Module ℝ V] [Module ℝ W] {ρ : Representation ℝ H V} {σ : Representation ℝ H W}
  (I : CentralInvolution H) (hi : I.inv.val.val = inversion)
  (T : ((cartesianRepReal H).tprod ρ).IntertwiningMap σ)
  {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hB : IsInvariantBilin σ B) (x : Vec3) {v : V} {w : W}

include hi in
private theorem dipole_inversion :
    σ I.inv (T (x ⊗ₜ[ℝ] v)) = -T (x ⊗ₜ[ℝ] ρ I.inv v) := by
  rw [← T.isIntertwining, Representation.tprod_apply, TensorProduct.map_tmul,
    show cartesianRepReal H I.inv x = -x from cartesian_isOddState I hi x,
    TensorProduct.neg_tmul, map_neg]

include hi hB in
/-- Laporte rule for an even initial state and an even final state. -/
theorem dipole_gerade_gerade (hv : IsEvenState I ρ v) (hw : IsEvenState I σ w) :
    B w (T (x ⊗ₜ[ℝ] v)) = 0 := by
  apply invariantBilin_even_odd_eq_zero I σ hB hw
  unfold IsOddState
  rw [dipole_inversion I hi T, show ρ I.inv v = v from hv]

include hi hB in
/-- Laporte rule for an odd initial state and an odd final state. -/
theorem dipole_ungerade_ungerade (hv : IsOddState I ρ v) (hw : IsOddState I σ w) :
    B w (T (x ⊗ₜ[ℝ] v)) = 0 := by
  apply invariantBilin_odd_even_eq_zero I σ hB hw
  unfold IsEvenState
  rw [dipole_inversion I hi T, show ρ I.inv v = -v from hv,
    TensorProduct.tmul_neg, map_neg, neg_neg]

end Cartesian

/-- Opposite parities allow a coupling but do not force it. The odd map sending
`(a, b)` to `(0, a)` has a unit forward element and a zero reverse element.
This example assumes inversion symmetry alone, without self-adjointness. -/
theorem allowed_but_zero :
    IsInvariantBilin planeRep planeDot ∧
    IsEvenState planeInversion planeRep (1, 0) ∧
    IsOddState planeInversion planeRep (0, 1) ∧
    ∃ D : Module.End ℝ (ℝ × ℝ), IsOddOp planeInversion planeRep D ∧
      planeDot (0, 1) (D (1, 0)) = 1 ∧ planeDot (1, 0) (D (0, 1)) = 0 := by
  obtain ⟨hb, _, _, he, ho⟩ := mutualExclusion_example
  refine ⟨hb, he, ho, LinearMap.prod 0 (LinearMap.fst ℝ ℝ ℝ), ?_, ?_⟩
  · intro v
    change ((0, -v.1) : ℝ × ℝ) = -(0, v.1)
    simp
  · norm_num [planeDot, LinearMap.BilinForm.linMulLin_apply]

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Transition power for a dimensionless reduced dipole amplitude. -/
def dipolePower (amplitude : ℂ)
    (reference : Quantity Power) :
    Quantity Power :=
  Quantity.cast (by dim_eq)
    ((⟨(‖amplitude‖ ^ 2)⟩ : Quantity Dimensionless) * reference)

@[chemlib_simp] theorem dipolePower_value
    (amplitude : ℂ)
    (reference : Quantity Power) :
    (dipolePower amplitude reference).value =
      (‖amplitude‖ ^ 2) * reference.value := by
  unfold dipolePower
  chemlib_units

@[chemlib_simp] theorem dipolePower_toUnits
    (u : UnitScale) (amplitude : ℂ)
    (reference : Quantity Power) :
    toUnits u (dipolePower amplitude reference) =
      (‖amplitude‖ ^ 2) * toUnits u reference := by
  rw [← toUnits_smul]
  apply congrArg (toUnits u)
  apply Quantity.value_injective
  rw [dipolePower_value, Quantity.smul_value]

@[chemlib_simp] theorem dipolePower_forbidden (reference : Quantity Power) :
    dipolePower 0 reference = 0 := by
  apply Quantity.value_injective
  simp [dipolePower_value]

end

end Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection

namespace Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection

open Chemlib.Foundations
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- A single polarized channel with dimensionless transition amplitude. -/
structure DipoleChannel where
  /-- Complex amplitude relative to a reference transition. -/
  amplitude : ℂ

instance : LinearTransportLaw DipoleChannel where
  L m := ‖m.amplitude‖ ^ 2
  J m x := ‖m.amplitude‖ ^ 2 * x
  nonneg _ := sq_nonneg _
  linear _ _ := rfl

/-- The response to a unit input gives the channel coefficient. -/
@[chemlib_simp] theorem DipoleChannel.unit_response (m : DipoleChannel) :
    LinearTransportLaw.J m 1 = ‖m.amplitude‖ ^ 2 := by
  rw [LinearTransportLaw.linear, mul_one]
  rfl

/-- Coherent power readings preserve the channel response. -/
@[chemlib_simp] theorem DipoleChannel.power_units (m : DipoleChannel)
    (s : UnitScale) (p : Quantity Power) :
    toUnits s (LinearTransportLaw.L m • p) = LinearTransportLaw.J m (toUnits s p) := by
  rw [LinearTransportLaw.linear]
  chemlib_units

/-- The amplitude law agrees with the measured dipole power. -/
@[chemlib_simp] theorem DipoleChannel.observed (m : DipoleChannel) (s : UnitScale)
    (p : Quantity Power) :
    toUnits s (dipolePower m.amplitude p) = LinearTransportLaw.J m (toUnits s p) := by
  rw [dipolePower_toUnits]
  rfl

end

end Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
