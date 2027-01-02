/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.QuantumChemistry.Continuum.DualPairingFenchel
public import Chemlib.QuantumChemistry.Continuum.ManyBodyQuadraticForm
public import Chemlib.QuantumChemistry.Continuum.ManyBodyHamiltonian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-! # Constrained-search density functionals

The definitions use normalized antisymmetric form-domain states and the
one-body marginal supplied by the continuum many-body interface.

## Physical Scope

The search uses normalized pure states of n + 1 particles, with unit Coulomb
repulsion. No minimizer or ground state is assumed to exist. The real-valued
dual is interpreted only on its effective domain, which contains the pairings
of all representable densities. No equality with the pure-state search is asserted.
-/

@[expose] public section

noncomputable section

namespace Chemlib.QuantumChemistry.Continuum

open MeasureTheory Set

/-- A density represented by a normalized antisymmetric form-domain state. -/
def RepresentableDensity (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : Prop :=
  ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1 ∧
    marginalDensity (H1As.toL2As ψ) = ρ

/-- The intrinsic kinetic and electron-repulsion form energy. -/
def intrinsicEnergy (n q : ℕ) (ψ : H1As (n + 1) q) : ℝ :=
  (kineticForm (n + 1) q ψ ψ).re + (repulsionForm (n + 1) q ψ ψ).re

/-- The constrained-search Levy--Lieb functional. -/
def levyLiebFunctional (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : ℝ :=
  sInf ((fun ψ : H1As (n + 1) q => intrinsicEnergy n q ψ) ''
    {ψ | ‖H1As.toL2As ψ‖ = 1 ∧ marginalDensity (H1As.toL2As ψ) = ρ})

/-- Pairing of a potential and a represented density. -/
def densityPotentialPairing (ρ : Pos3 →ₘ[volume] ℝ) (v : PotentialSpaceV) : ℝ :=
  ∫ x, v x * ρ x

/-- Total form energy of a normalized state in a one-body potential. -/
def totalEnergy (n q : ℕ) (v : PotentialSpaceV) (ψ : H1As (n + 1) q) : ℝ :=
  intrinsicEnergy n q ψ + densityPotentialPairing (marginalDensity (H1As.toL2As ψ)) v

/-- The wavefunction Rayleigh--Ritz ground-state energy. -/
def groundEnergyOfPotential (n q : ℕ) (v : PotentialSpaceV) : ℝ :=
  sInf ((fun ψ : H1As (n + 1) q => totalEnergy n q v ψ) ''
    {ψ | ‖H1As.toL2As ψ‖ = 1})

/-- Evaluation of the negative of a potential functional. -/
def evalNegPairing :
    PotentialSpaceV →ₗ[ℝ] (PotentialSpaceV →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun Λ => -Λ v
      map_add' Λ Γ := by simp [add_comm]
      map_smul' c Λ := by simp [smul_eq_mul] }
  map_add' v w := by
    apply LinearMap.ext
    intro Λ
    simp [add_comm]
  map_smul' c v := by
    apply LinearMap.ext
    intro Λ
    simp [smul_eq_mul]

/-- The Lieb functional as a Fenchel conjugate of the ground-energy map. -/
def liebFunctionalDual (n q : ℕ) (Λ : PotentialSpaceV →ₗ[ℝ] ℝ) : ℝ :=
  dualFenchelConjugate evalNegPairing (fun v => -groundEnergyOfPotential n q v) Λ

/-- The Lieb functional is the supremum of ground-energy affine bounds. -/
def liebFunctional (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) : ℝ :=
  sSup ((fun v : PotentialSpaceV => groundEnergyOfPotential n q v -
    densityPotentialPairing ρ v) '' (Set.univ : Set PotentialSpaceV))

theorem representableDensity_nonneg {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : ∀ᵐ x ∂volume, 0 ≤ ρ x := by
  obtain ⟨ψ, -, hψ⟩ := hρ
  rw [← hψ]
  exact marginalDensity_nonneg _

theorem representableDensity_integral {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : ∫ x, ρ x = (n + 1 : ℕ) := by
  obtain ⟨ψ, hnorm, hψ⟩ := hρ
  rw [← hψ, integral_marginalDensity]
  simp [hnorm]

theorem representableDensity_pairing_integrable {n q : ℕ}
    {ρ : Pos3 →ₘ[volume] ℝ} (hρ : RepresentableDensity n q ρ) (v : PotentialSpaceV) :
    Integrable (fun x => v x * ρ x) volume := by
  obtain ⟨ψ, -, hψ⟩ := hρ
  have hi : ∀ j : Fin (n + 1), Integrable (fun X => v (particlePos j X) *
      ‖(H1As.toL2As ψ).val X‖ ^ 2) := by
    intro j
    convert (FormBoundedPotential.integrable_signed
        (FormBoundedPotential.ofPotentialSpaceV n q v) ψ j) using 1
    simp [FormBoundedPotential.ofPotentialSpaceV_pot, H1As.toL2As_val, H1As.toL2_apply]
  have hp := (oneBodyPotential_pairing_eq_density_integral
    (H1As.toL2As ψ) v (FormBoundedPotential.ofPotentialSpaceV n q v).measurable hi).1
  rw [← hψ]
  apply hp.congr
  filter_upwards [marginalDensity_ae (H1As.toL2As ψ)] with x hx
  simp [hx]

theorem oneBodyPotential_pairing_eq_density_integral' {n q : ℕ}
    (ψ : H1As (n + 1) q) (v : PotentialSpaceV) :
    (oneBodyForm (.ofPotentialSpaceV n q v) ψ ψ).re = densityPotentialPairing
      (marginalDensity (H1As.toL2As ψ)) v := by
  calc
    _ = ∫ x, v x * marginalDensityFun (H1As.toL2As ψ) x :=
      oneBodyForm_density_pairing _ _
    _ = ∫ x, v x * marginalDensity (H1As.toL2As ψ) x := by
      apply integral_congr_ae
      filter_upwards [marginalDensity_ae (H1As.toL2As ψ)] with x hx
      simp [hx]
    _ = _ := rfl

/-- Integration against a density with integrable products for all potentials. -/
def densityPairingOfIntegrable (ρ : Pos3 →ₘ[volume] ℝ)
    (hi : ∀ v : PotentialSpaceV, Integrable (fun x => v x * ρ x) volume) :
    PotentialSpaceV →ₗ[ℝ] ℝ where
  toFun v := densityPotentialPairing ρ v
  map_add' v w := by
    unfold densityPotentialPairing
    rw [← integral_add (hi v) (hi w)]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_add v.val w.val] with x hx
    change (v + w : PotentialSpaceV) x = v x + w x at hx
    simp only [hx, add_mul]
  map_smul' c v := by
    unfold densityPotentialPairing
    calc
      _ = ∫ x, c * (v x * ρ x) := by
        apply integral_congr_ae
        filter_upwards [AEEqFun.coeFn_smul c v.val] with x hx
        change (c • v : PotentialSpaceV) x = c * v x at hx
        simp only [hx]
        ring
      _ = _ := by simpa [smul_eq_mul] using integral_const_mul c (fun x => v x * ρ x)

/-- The linear density-potential pairing for a represented density. -/
def densityFunctional {n q : ℕ} (ρ : Pos3 →ₘ[volume] ℝ)
    (hρ : RepresentableDensity n q ρ) : PotentialSpaceV →ₗ[ℝ] ℝ :=
  densityPairingOfIntegrable ρ (representableDensity_pairing_integrable hρ)

/-- Integration against a density that pairs integrably with every potential.
For densities outside this class the linear map defaults to zero. -/
def densityPairingFunctional (ρ : Pos3 →ₘ[volume] ℝ) : PotentialSpaceV →ₗ[ℝ] ℝ := by
  classical
  exact if hi : ∀ v : PotentialSpaceV, Integrable (fun x => v x * ρ x) volume then
    densityPairingOfIntegrable ρ hi else 0

theorem densityPairingFunctional_apply {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) (v : PotentialSpaceV) :
    densityPairingFunctional ρ v = densityPotentialPairing ρ v := by
  rw [densityPairingFunctional, dite_eq_left (representableDensity_pairing_integrable hρ)]
  rfl

theorem bddBelow_intrinsicEnergy (n q : ℕ) (ρ : Pos3 →ₘ[volume] ℝ) :
    BddBelow ((fun ψ : H1As (n + 1) q => intrinsicEnergy n q ψ) ''
      {ψ | ‖H1As.toL2As ψ‖ = 1 ∧ marginalDensity (H1As.toL2As ψ) = ρ}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, -, rfl⟩
  unfold intrinsicEnergy
  exact add_nonneg (by rw [kineticForm_diag_re]; nlinarith [quad_grad_nonneg ψ])
    (repulsionForm_diag_re_nonneg ψ)

theorem bddBelow_totalEnergy (n q : ℕ) (v : PotentialSpaceV) :
    BddBelow ((fun ψ : H1As (n + 1) q => totalEnergy n q v ψ) ''
      {ψ | ‖H1As.toL2As ψ‖ = 1}) := by
  let V := FormBoundedPotential.ofPotentialSpaceV n q v
  obtain ⟨C, -, hC⟩ := manyBodyForm_quarter_lower
    V (lam := 1) (by positivity)
  refine ⟨-C, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  change ‖H1As.toL2As ψ‖ = 1 at hψ
  have h := hC ψ
  rw [manyBodyForm_diag_re] at h
  have hpair : (oneBodyForm V ψ ψ).re =
      densityPotentialPairing (marginalDensity (H1As.toL2As ψ)) v := by
    rw [oneBodyForm_density_pairing V]
    apply integral_congr_ae
    filter_upwards [marginalDensity_ae (H1As.toL2As ψ)] with x hx
    dsimp [V]
    rw [hx]
    rw [FormBoundedPotential.ofPotentialSpaceV_pot]
  have hr : 0 ≤ (repulsionForm (n + 1) q ψ ψ).re := repulsionForm_diag_re_nonneg ψ
  have hg : 0 ≤ ψ.val.gradNormSq := quad_grad_nonneg ψ
  have hn : ‖H1As.toL2As ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
  have hbase : -C ≤ (1 / 4 : ℝ) * ψ.val.gradNormSq - C := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hg]
  have hform : (1 / 4 : ℝ) * ψ.val.gradNormSq - C ≤
      (1 / 2 : ℝ) * ψ.val.gradNormSq + (oneBodyForm V ψ ψ).re +
        (repulsionForm (n + 1) q ψ ψ).re := by
    rw [hn] at h
    linarith
  have henergy : -C ≤ totalEnergy n q v ψ := by
    calc
      -C ≤ (1 / 4 : ℝ) * ψ.val.gradNormSq - C := hbase
      _ ≤ (1 / 2 : ℝ) * ψ.val.gradNormSq + (oneBodyForm V ψ ψ).re +
          (repulsionForm (n + 1) q ψ ψ).re := hform
      _ = (1 / 2 : ℝ) * ψ.val.gradNormSq + densityPotentialPairing
          (marginalDensity (H1As.toL2As ψ)) v +
          (repulsionForm (n + 1) q ψ ψ).re := by rw [hpair]
      _ = totalEnergy n q v ψ := by
        rw [totalEnergy, intrinsicEnergy, kineticForm_diag_re]
        ac_rfl
  exact henergy

theorem groundEnergy_le_levyLieb_add_pairing {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (v : PotentialSpaceV) (hρ : RepresentableDensity n q ρ)
    (hbd : BddBelow ((fun ψ : H1As (n + 1) q => totalEnergy n q v ψ) ''
      {ψ | ‖H1As.toL2As ψ‖ = 1})) :
    groundEnergyOfPotential n q v ≤ levyLiebFunctional n q ρ + densityPotentialPairing ρ v := by
  obtain ⟨ψ₀, hnorm₀, hρ₀⟩ := hρ
  let S : Set (H1As (n + 1) q) := {ψ |
    ‖H1As.toL2As ψ‖ = 1 ∧ marginalDensity (H1As.toL2As ψ) = ρ}
  have hle : ∀ ψ ∈ S, groundEnergyOfPotential n q v ≤
      intrinsicEnergy n q ψ + densityPotentialPairing ρ v := by
    intro ψ hψ
    have hground : groundEnergyOfPotential n q v ≤ totalEnergy n q v ψ := by
      apply csInf_le hbd
      exact ⟨ψ, hψ.1, rfl⟩
    rw [totalEnergy, hψ.2] at hground
    exact hground
  have hground : groundEnergyOfPotential n q v ≤ levyLiebFunctional n q ρ +
      densityPotentialPairing ρ v := by
    have hi : ∀ ψ ∈ S, groundEnergyOfPotential n q v -
        densityPotentialPairing ρ v ≤ intrinsicEnergy n q ψ := by
      intro ψ hψ
      linarith [hle ψ hψ]
    have hll : groundEnergyOfPotential n q v - densityPotentialPairing ρ v ≤
        sInf ((fun ψ : H1As (n + 1) q => intrinsicEnergy n q ψ) '' S) := by
      apply le_csInf
      · exact ⟨intrinsicEnergy n q ψ₀, ⟨ψ₀, ⟨hnorm₀, hρ₀⟩, rfl⟩⟩
      · rintro _ ⟨ψ, hψ, rfl⟩
        exact hi ψ hψ
    exact sub_le_iff_le_add.mp (by simpa [levyLiebFunctional, S] using hll)
  exact hground

theorem groundEnergy_eq_inf_levyLieb (n q : ℕ) (v : PotentialSpaceV)
    (hunit : ∃ ψ : H1As (n + 1) q, ‖H1As.toL2As ψ‖ = 1) :
    groundEnergyOfPotential n q v = sInf {e : ℝ | ∃ ρ, RepresentableDensity n q ρ ∧
      e = levyLiebFunctional n q ρ + densityPotentialPairing ρ v} := by
  have hbd := bddBelow_totalEnergy n q v
  let W : Set ℝ := (fun ψ : H1As (n + 1) q => totalEnergy n q v ψ) ''
      {ψ | ‖H1As.toL2As ψ‖ = 1}
  let D : Set ℝ := {e : ℝ | ∃ ρ, RepresentableDensity n q ρ ∧
      e = levyLiebFunctional n q ρ + densityPotentialPairing ρ v}
  have hW : W.Nonempty := by
    obtain ⟨ψ, hψ⟩ := hunit
    exact ⟨totalEnergy n q v ψ, ⟨ψ, hψ, rfl⟩⟩
  have hD : D.Nonempty := by
    obtain ⟨ψ, hψ⟩ := hunit
    let ρ : Pos3 →ₘ[volume] ℝ := marginalDensity (H1As.toL2As ψ)
    have hr : RepresentableDensity n q ρ := ⟨ψ, hψ, rfl⟩
    refine ⟨levyLiebFunctional n q ρ + densityPotentialPairing ρ v, ρ, hr, rfl⟩
  have hground : ∃ a : ℝ, a ≤ groundEnergyOfPotential n q v := by
    obtain ⟨a, ha⟩ := hbd
    refine ⟨a, ?_⟩
    apply le_csInf hW
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ha ⟨ψ, hψ, rfl⟩
  have hDb : BddBelow D := by
    obtain ⟨a, ha⟩ := hground
    refine ⟨a, ?_⟩
    rintro _ ⟨ρ, hr, rfl⟩
    have hle := groundEnergy_le_levyLieb_add_pairing v hr hbd
    linarith
  have hleft : groundEnergyOfPotential n q v ≤ sInf D := by
    apply le_csInf hD
    rintro _ ⟨ρ, hr, rfl⟩
    exact groundEnergy_le_levyLieb_add_pairing v hr hbd
  have hright : sInf D ≤ groundEnergyOfPotential n q v := by
    change sInf D ≤ sInf W
    apply le_csInf hW
    rintro _ ⟨ψ, hψ, rfl⟩
    let ρ : Pos3 →ₘ[volume] ℝ := marginalDensity (H1As.toL2As ψ)
    have hr : RepresentableDensity n q ρ := ⟨ψ, hψ, rfl⟩
    have hbρ := bddBelow_intrinsicEnergy n q ρ
    have hm : intrinsicEnergy n q ψ ∈
        (fun φ : H1As (n + 1) q => intrinsicEnergy n q φ) ''
          {φ | ‖H1As.toL2As φ‖ = 1 ∧ marginalDensity (H1As.toL2As φ) = ρ} :=
      ⟨ψ, ⟨hψ, rfl⟩, rfl⟩
    have hll : levyLiebFunctional n q ρ ≤ intrinsicEnergy n q ψ := csInf_le hbρ hm
    have hDmem : levyLiebFunctional n q ρ + densityPotentialPairing ρ v ∈ D :=
      ⟨ρ, hr, rfl⟩
    have hmin := csInf_le hDb hDmem
    change sInf D ≤ totalEnergy n q v ψ
    rw [totalEnergy]
    linarith
  exact le_antisymm hleft hright

theorem liebFunctional_eq_dualFenchel {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) :
    liebFunctional n q ρ = liebFunctionalDual n q (densityFunctional ρ hρ) := by
  unfold liebFunctional liebFunctionalDual dualFenchelConjugate
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨v, -, rfl⟩
    refine ⟨v, mem_univ _, ?_⟩
    simp [evalNegPairing, densityFunctional, densityPairingOfIntegrable, densityPotentialPairing]
    ring
  · rintro ⟨v, -, rfl⟩
    refine ⟨v, mem_univ _, ?_⟩
    simp [evalNegPairing, densityFunctional, densityPairingOfIntegrable, densityPotentialPairing]
    ring

theorem lieb_le_levyLieb {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : liebFunctional n q ρ ≤ levyLiebFunctional n q ρ := by
  have hbd (v : PotentialSpaceV) := bddBelow_totalEnergy n q v
  have hpoint : ∀ v : PotentialSpaceV,
      groundEnergyOfPotential n q v - densityPotentialPairing ρ v ≤
        levyLiebFunctional n q ρ := by
    intro v
    have h := groundEnergy_le_levyLieb_add_pairing v hρ (hbd v)
    linarith
  unfold liebFunctional
  apply csSup_le
  · exact ⟨groundEnergyOfPotential n q 0 - densityPotentialPairing ρ 0,
      ⟨0, Set.mem_univ _, rfl⟩⟩
  · rintro _ ⟨v, -, rfl⟩
    exact hpoint v

/-- The functionals for which the real Lieb supremum is finite. -/
def liebEffectiveDomain (n q : ℕ) : Set (PotentialSpaceV →ₗ[ℝ] ℝ) :=
  {Λ | BddAbove (dualFenchelValues evalNegPairing (fun v => -groundEnergyOfPotential n q v) Λ)}

/-- The constrained-search energy bounds every affine value of a represented density. -/
theorem densityPairingFunctional_mem_liebEffectiveDomain {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) :
    densityPairingFunctional ρ ∈ liebEffectiveDomain n q := by
  refine ⟨levyLiebFunctional n q ρ, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  change -densityPairingFunctional ρ v - -groundEnergyOfPotential n q v ≤ _
  rw [densityPairingFunctional_apply hρ, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact sub_le_iff_le_add.mpr (groundEnergy_le_levyLieb_add_pairing v hρ
    (bddBelow_totalEnergy n q v))

theorem liebEffectiveDomain_nonempty {n q : ℕ} {ρ : Pos3 →ₘ[volume] ℝ}
    (hρ : RepresentableDensity n q ρ) : (liebEffectiveDomain n q).Nonempty :=
  ⟨_, densityPairingFunctional_mem_liebEffectiveDomain hρ⟩

private theorem lieb_combination_bound {n q : ℕ} {Λ Γ : PotentialSpaceV →ₗ[ℝ] ℝ}
    (hΛ : Λ ∈ liebEffectiveDomain n q) (hΓ : Γ ∈ liebEffectiveDomain n q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • liebFunctionalDual n q Λ + b • liebFunctionalDual n q Γ ∈
      upperBounds (dualFenchelValues evalNegPairing (fun v => -groundEnergyOfPotential n q v)
        (a • Λ + b • Γ)) := by
  rintro _ ⟨v, -, rfl⟩
  have bound (Φ : PotentialSpaceV →ₗ[ℝ] ℝ) (hΦ : Φ ∈ liebEffectiveDomain n q) :
      evalNegPairing v Φ - -groundEnergyOfPotential n q v ≤ liebFunctionalDual n q Φ :=
    le_csSup hΦ ⟨v, mem_univ _, rfl⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc
    _ = a * (evalNegPairing v Λ - -groundEnergyOfPotential n q v) +
        b * (evalNegPairing v Γ - -groundEnergyOfPotential n q v) := by
      linear_combination -groundEnergyOfPotential n q v * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (bound Λ hΛ) ha)
      (mul_le_mul_of_nonneg_left (bound Γ hΓ) hb)

theorem liebEffectiveDomain_convex (n q : ℕ) : Convex ℝ (liebEffectiveDomain n q) := by
  intro Λ hΛ Γ hΓ a b ha hb hab
  exact ⟨_, lieb_combination_bound hΛ hΓ ha hb hab⟩

theorem liebFunctional_convex (n q : ℕ) :
    ConvexOn ℝ (liebEffectiveDomain n q) (liebFunctionalDual n q) := by
  refine ⟨liebEffectiveDomain_convex n q, ?_⟩
  intro Λ hΛ Γ hΓ a b ha hb hab
  exact csSup_le ⟨_, 0, mem_univ _, rfl⟩ (lieb_combination_bound hΛ hΓ ha hb hab)

set_option linter.concreteInstances false in
theorem liebFunctional_weak_lsc (n q : ℕ)
    [TopologicalSpace (PotentialSpaceV →ₗ[ℝ] ℝ)]
    (hcont : ∀ v : PotentialSpaceV, Continuous (fun Λ => evalNegPairing v Λ)) :
    LowerSemicontinuousOn (liebFunctionalDual n q) (liebEffectiveDomain n q) := by
  unfold liebFunctionalDual dualFenchelConjugate
  simp only [image_univ]
  apply lowerSemicontinuousOn_ciSup
    (f := fun v Λ => evalNegPairing v Λ - -groundEnergyOfPotential n q v)
  · intro Λ hΛ
    simpa only [liebEffectiveDomain, mem_ofPred_eq, dualFenchelValues, image_univ] using hΛ
  · intro v
    have hc := (hcont v).sub (continuous_const (y := -groundEnergyOfPotential n q v))
    exact hc.lowerSemicontinuous.lowerSemicontinuousOn _

end Chemlib.QuantumChemistry.Continuum
