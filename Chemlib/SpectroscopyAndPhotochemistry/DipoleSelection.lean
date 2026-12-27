/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.QuantumChemistry.WignerEckart
public import Chemlib.SpectroscopyAndPhotochemistry.MolecularOrbitalSelection

public import Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
public import Chemlib.Foundations.Units
public import Chemlib.Meta.DimEq
public import Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum
public import Chemlib.SpectroscopyAndPhotochemistry.StarkEffect
public import Chemlib.QuantumChemistry.PerturbationSeries
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets

/-!
# Reduced rotor matrix elements and the analytic Stark branch

## Physical scope

- **Physical idealizations**: Rigid rotor with one reduced state per `J` multiplet, a
  reduced dipole operator coupling adjacent `J` multiplets (`ΔJ = ±1`), the diagonal
  Casimir operator `J(J + 1)`, and a linear Stark perturbation of a separated sector plus
  scalar induced work.
- **Validity regime**: Finite truncation `N` of rotational levels; nonzero transition
  dipoles `d` for selection-rule statements, separated sector gaps `δ ≤ |gap i|`, symmetric
  blocks, positive rotational constant `B` and energy scale `kT`, and field
  `|F| * perturbationNorm < δ / 8` for analytic convergence.
- **Failure modes**: Truncation-boundary effects, degenerate gaps, nonsymmetric blocks,
  fields outside the convergence radius, and omitted induced work lie outside the stated
  hypotheses.
- **Regime-independent results**: `dipole_symmetric`, `casimir_identity`, `allowed_iff`,
  `forbidden`, `branch_ratio`, `jet_coefficients`, `field_convergence`, `ground_gap` and
  `linear_gap`.
-/

@[expose] public section

namespace Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection

open RotationalSpectrum StarkEffect QuantumChemistry
open scoped Topology

noncomputable section

variable {N : ℕ}

/-- One reduced state per J multiplet. The weight is indexed by the lower level. -/
def raising (d : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i.val = j.val + 1 then d j else 0

/-- Symmetric nearest-neighbor dipole operator connecting adjacent `J` multiplets. -/
def dipole (d : Fin N → ℝ) := raising d + (raising d).transpose

/-- Diagonal rigid-rotor Casimir operator `J(J + 1)` in reduced units. -/
def casimir (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => energy 1 i.val

/-- Matrix commutator `C * D - D * C`. -/
def comm (C D : Matrix (Fin N) (Fin N) ℝ) := C * D - D * C

/-- The real dipole matrix is Hermitian. -/
theorem dipole_symmetric (d : Fin N → ℝ) : (dipole d).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [dipole, add_comm]

/-- In units of ħ² the rank-one ladder satisfies [C,[C,D]] = 2(CD+DC),
including at the finite truncation boundary. -/
theorem casimir_identity (d : Fin N → ℝ) :
    comm (casimir N) (comm (casimir N) (dipole d)) =
      (2 : ℝ) • (casimir N * dipole d + dipole d * casimir N) := by
  ext i j
  simp only [comm, casimir, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, dipole, raising,
    Matrix.of_apply, Matrix.transpose_apply, energy]
  split_ifs with h _ k
  · omega
  · rw [h, Nat.cast_add, Nat.cast_one]
    ring
  · rw [k, Nat.cast_add, Nat.cast_one]
    ring
  · ring

/-- With nonzero couplings the allowed transitions are exactly adjacent levels. -/
theorem allowed_iff (d : Fin N → ℝ) (h : ∀ j, d j ≠ 0) (i j : Fin N) :
    dipole d i j ≠ 0 ↔ i.val = j.val + 1 ∨ j.val = i.val + 1 := by
  simp only [dipole, raising, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply]
  split_ifs with a _ b
  · omega
  · simp [h, a]
  · simp [h, b]
  · simp [a, b]

/-- Absolute transition energy is the positive frequency factor in units h = 1. -/
def strength (B kT : ℝ) (d : Fin N → ℝ) (i j : Fin N) : ℝ :=
  lineIntensity B kT j.val * (dipole d i j)^2 * |energy B i.val - energy B j.val|

/-- A nonadjacent transition has zero dipole element and zero strength. -/
theorem forbidden (B kT : ℝ) (d : Fin N → ℝ) (i j : Fin N)
    (a : i.val ≠ j.val + 1) (b : j.val ≠ i.val + 1) :
    dipole d i j = 0 ∧ strength B kT d i j = 0 := by
  simp [strength, dipole, raising, a, b]

/-- R and P transitions out of the same occupied multiplet, with positive
frequency magnitudes. The common Boltzmann population cancels. -/
theorem branch_ratio {B kT : ℝ} (hb : 0 < B) (_ht : 0 < kT)
    (d : Fin N → ℝ) (lo j hi : Fin N) (hl : j.val = lo.val + 1)
    (hu : hi.val = j.val + 1) (dl : d lo ≠ 0) (dj : d j ≠ 0) :
    0 < strength B kT d hi j ∧ 0 < strength B kT d lo j ∧
      strength B kT d hi j / strength B kT d lo j =
        (d j)^2 * linePosition B j.val / ((d lo)^2 * linePosition B lo.val) := by
  have hp := lineIntensity_pos B kT j.val (by positivity)
  have hr := linePosition_pos (J := j.val) hb (by positivity)
  have hq := linePosition_pos (J := lo.val) hb (by positivity)
  have r : dipole d hi j = d j := by
    simp [dipole, raising, hu]
    omega
  have p : dipole d lo j = d lo := by
    simp [dipole, raising, Function.swap, hl]
    omega
  have er : energy B hi.val - energy B j.val = linePosition B j.val := by
    rw [hu, Nat.cast_add, Nat.cast_one, linePosition]
  have ep : energy B j.val - energy B lo.val = linePosition B lo.val := by
    rw [hl, Nat.cast_add, Nat.cast_one, linePosition]
  unfold strength
  rw [r, p, er, abs_sub_comm (energy B lo.val), ep, abs_of_pos hr, abs_of_pos hq]
  refine ⟨by positivity, by positivity, ?_⟩
  rw [mul_assoc, mul_assoc (lineIntensity _ _ _), mul_div_mul_left _ _ hp.ne']

variable {s : Sector N} {δ B μ F α l q : ℝ}

/-- Uniform lower bound `δ` on the absolute energy-gap magnitude `|s.gap i|` in `s`. -/
def Separated (s : Sector N) (δ : ℝ) : Prop := ∀ i, δ ≤ |s.gap i|

/-- A positive separation bound excludes zero gaps. -/
theorem nondegenerate (hd : 0 < δ) (hg : Separated s δ) (i : Fin N) : s.gap i ≠ 0 :=
  abs_pos.mp (hd.trans_le (hg i))

/-- Field is the analytic parameter. The perturbation includes the permanent
dipole but excludes the scalar induced work, which is quadratic in field. -/
def starkSeries (s : Sector N) (μ : ℝ) (hg : ∀ i, s.gap i ≠ 0)
    (hs : ∀ i j, s.block i j = s.block j i) : PerturbationSeries.ModelAssumptions N where
  base := 0
  level := s.gap
  simple := hg
  diagonal := -μ * s.diagonal
  coupling i := ((-μ * s.coupling i : ℝ) : ℂ)
  block := Matrix.of fun i j => ((-μ * s.block i j : ℝ) : ℂ)
  hermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [hs i j]

/-- The perturbation series recovers the first two energy-jet coefficients. -/
theorem jet_coefficients (j : EnergyJet s μ F α l q) (hg : ∀ i, s.gap i ≠ 0)
    (hs : ∀ i k, s.block i k = s.block k i) :
    let P := starkSeries s μ hg hs
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin N → ℂ), AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, P.Eigenpair t (e t) (w t)) ∧
      (l : ℂ) = F * deriv e 0 ∧
      (q : ℂ) = (F : ℂ)^2 * (iteratedDeriv 2 e 0 / 2) + inducedWork α F := by
  intro P
  obtain ⟨e, w, he, hw, _, h0, h⟩ := P.analytic_eigenpair
  refine ⟨e, w, he, h, ?_, ?_⟩
  · rw [firstOrder_diagonal j, (P.first_order hw h0 h).deriv]
    simp only [P, starkSeries, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  · rw [secondOrder_spectralSum j hg, P.second_order hw h0 h, inducedWork_quadratic]
    simp only [P, starkSeries, Complex.normSq_ofReal]
    simp only [Complex.ofReal_zero, sub_zero,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_ofNat]
    rw [mul_neg, ← neg_mul, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
    rw [sub_eq_add_neg]
    apply congrArg₂ (· + ·) _ (by ring)
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- A sufficiently weak field gives convergence of the Stark perturbation series. -/
theorem field_convergence (μ : ℝ) (hd : 0 < δ) (hg : Separated s δ)
    (hs : ∀ i j, s.block i j = s.block j i) (hb : 0 < B)
    (hn : (starkSeries s μ (nondegenerate hd hg) hs).perturbationNorm ≤ B)
    (hf : |F| * B < δ / 8) :
    let P := starkSeries s μ (nondegenerate hd hg) hs
    |F| * P.perturbationNorm < δ / 8 ∧
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin N → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
      (r : FormalMultilinearSeries ℂ ℂ (Fin N → ℂ)),
      HasFPowerSeriesOnBall e p 0 (ENNReal.ofReal (δ / (8 * B))) ∧
      HasFPowerSeriesOnBall w r 0 (ENNReal.ofReal (δ / (8 * B))) ∧
      P.Eigenpair F (e F) (w F) ∧ ‖w F‖ ≤ 1 := by
  intro P
  have hgap : ∀ i, δ ≤ |P.level i - P.base| := by
    simpa only [P, starkSeries, sub_zero] using (show ∀ i, δ ≤ |s.gap i| from hg)
  have ht : ‖(F : ℂ)‖ < δ / (8 * B) := by
    rw [Complex.norm_real, Real.norm_eq_abs, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨e, w, p, r, he, hw, _, _, h⟩ := P.convergent_series_on_ball hd hb hgap hn
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (abs_nonneg F)) hf,
    e, w, p, r, he, hw, h F ht⟩

/-- The ground rotor sector has a symmetric block and separation at least twice B. -/
theorem ground_gap (hb : 0 < B) :
    Separated (groundSector B) (2 * B) ∧
      ∀ i j, (groundSector B).block i j = (groundSector B).block j i := by
  refine ⟨fun i => ?_, fun _ _ => rfl⟩
  simp [groundSector, linePosition_eq, abs_of_pos hb]

/-- The excited linear rotor sector has a symmetric block and separation at least twice B. -/
theorem linear_gap (hb : 0 < B) {J : ℕ} (hj : 0 < J) (M : ℤ) :
    Separated (linearSector B J M) (2 * B) ∧
      ∀ i j, (linearSector B J M).block i j = (linearSector B J M).block j i := by
  refine ⟨fun i => ?_, fun _ _ => rfl⟩
  have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hj
  fin_cases i
  · change 2 * B ≤ |(linearSector B J M).gap 0|
    rw [(rotor_signedGaps B J M).1, abs_of_neg (by nlinarith)]
    nlinarith
  · change 2 * B ≤ |(linearSector B J M).gap 1|
    rw [(rotor_signedGaps B J M).2, abs_of_pos (by positivity)]
    nlinarith

open Chemlib.Foundations.Premises

/-- The common thermal population cancels in the ratio of the two allowed branches. -/
@[chemlib_simp] theorem thermal_branch_ratio (k : BoltzmannConstant) (temp : PositiveTemperature)
    (hb : 0 < B) (d : Fin N → ℝ) (lo j hi : Fin N) (hl : j.val = lo.val + 1)
    (hu : hi.val = j.val + 1) (dl : d lo ≠ 0) (dj : d j ≠ 0) :
    strength B (k.kB * temp.T) d hi j / strength B (k.kB * temp.T) d lo j =
      (d j)^2 * linePosition B j.val / ((d lo)^2 * linePosition B lo.val) :=
  (branch_ratio hb (mul_pos k.kB_pos temp.T_pos) d lo j hi hl hu dl dj).2.2

open Chemlib.Structure.PointGroupOperations Chemlib.Structure.PointGroupRepresentation
open RepresentationSelection
open scoped TensorProduct

/-- A zero dipole character sum suppresses the line even for adjacent rotor levels. -/
theorem strength_eq_zero_of_char_sum_zero {G : Subgroup O3} [Fintype G]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ρ : Representation ℝ G V} {σ : Representation ℝ G W}
    (h : ∑ g : G, σ.character g * ((g⁻¹).val.val.trace * ρ.character g⁻¹) = 0)
    (T : ((cartesianRepReal G).tprod ρ).IntertwiningMap σ)
    (x : Vec3) (v : V) (readout : W →ₗ[ℝ] ℝ) (B kT : ℝ)
    (d : Fin N → ℝ) (i j : Fin N) (hd : dipole d i j = readout (T (x ⊗ₜ[ℝ] v))) :
    strength B kT d i j = 0 := by
  rw [dipole_transition_forbidden_of_char_sum_zero h T] at hd
  simp [strength, hd]

open Chemlib.Foundations.Units

/-- The permanent dipole times the electric field gives the first-order Stark energy. -/
def firstOrderEnergy (s : Sector N) (μ : Quantity (Charge + base .length))
    (field : Quantity (ElectricPotential - base .length)) : Quantity Energy :=
  Quantity.cast (by dim_eq) (-(μ * field) * (⟨s.diagonal⟩ : Quantity Dimensionless))

/-- The linear term of the energy jet is the dimensional Stark shift. -/
theorem firstOrderEnergy_eq {μ : Quantity (Charge + base .length)}
    {field : Quantity (ElectricPotential - base .length)}
    (j : EnergyJet s μ.value field.value α l q) : (firstOrderEnergy s μ field).value = l :=
  (firstOrder_diagonal j).symm

end
end Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection

namespace Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection

open Chemlib.Foundations
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

noncomputable section

/-- Weak probe response of a rotational line, with energies in one reference unit. -/
structure RotorLine (n : ℕ) where
  /-- Rotational constant. -/
  B : ℝ
  /-- Thermal energy. -/
  kT : ℝ
  /-- Reduced dipole matrix elements. -/
  d : Fin n → ℝ
  /-- Final state. -/
  i : Fin n
  /-- Initial state. -/
  j : Fin n
  /-- Positive thermal energy. -/
  warm : 0 < kT
  /-- Positive rotational constant. -/
  rotor : 0 < B

variable {n : ℕ}

/-- A rotor line scales incident intensity by its nonnegative transition strength. -/
instance : LinearTransportLaw (RotorLine n) where
  L m := strength m.B m.kT m.d m.i m.j
  J m x := strength m.B m.kT m.d m.i m.j * x
  nonneg m := by
    exact mul_nonneg (mul_nonneg
      (RotationalSpectrum.lineIntensity_pos _ _ _ (Nat.cast_nonneg _)).le (sq_nonneg _))
      (abs_nonneg _)
  linear _ _ := rfl

open Chemlib.QuantumChemistry.WignerEckart Chemlib.Foundations.Premises

/-- The tensor transition strength weights the photon energy in any unit system. -/
theorem tensor_line_units {a b c : ℕ} (m : TensorChannel a b c) (p : PlanckConstant)
    (ν : Quantity Frequency) (s : UnitScale) :
    toUnits s (componentEnergy m.tensor m.out m.input
      (MolecularOrbitalSelection.transition p ν)) =
      LinearTransportLaw.J m (toUnits s (planckQuantity p) * toUnits s ν) := by
  rw [componentEnergy_units, MolecularOrbitalSelection.frequency_units]
  rfl

/-- A forbidden pair transmits no line strength at any incident intensity. -/
theorem RotorLine.dark (m : RotorLine n) (x : ℝ) (a : m.i.val ≠ m.j.val + 1)
    (b : m.j.val ≠ m.i.val + 1) : LinearTransportLaw.J m x = 0 := by
  change strength m.B m.kT m.d m.i m.j * x = 0
  rw [(forbidden _ _ _ _ _ a b).2, zero_mul]

end

end Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection
