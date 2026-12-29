module

public import Chemlib.QuantumChemistry.Operators.SelfAdjoint
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.QuantumChemistry.AdditionTheorem.Units
public import Chemlib.QuantumChemistry.ClebschGordan.Units
public import Chemlib.QuantumChemistry.DegeneratePerturbation
public import Chemlib.QuantumChemistry.ElectronicStructure
public import Chemlib.QuantumChemistry.HylleraasUndheimMacDonald
public import Chemlib.QuantumChemistry.KramersDegeneracy
public import Chemlib.QuantumChemistry.LowdinOrthogonalization
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.KatoRellich
public import Chemlib.QuantumChemistry.Operators.Uncertainty
public import Chemlib.QuantumChemistry.WignerEckart
public import Chemlib.SpectroscopyAndPhotochemistry.DipoleSelection
public import Chemlib.SpectroscopyAndPhotochemistry.ExcitonCoupling
public import Chemlib.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer
public import Chemlib.SpectroscopyAndPhotochemistry.TermSymbols

/-! # Energy gaps and spectroscopic observables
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

namespace Chemlib.QuantumChemistry.QuantumSpectroscopySynthesis

open Chemlib.Foundations Premises Units UnitSystems QuantityBridge

open Chemlib.SpectroscopyAndPhotochemistry TermSymbols ResonanceEnergyTransfer
open Operators QuantumHamiltonianSystem ClebschGordan AngularMomentum
open scoped Matrix ComplexOrder

variable {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjacent spin-orbit eigenvalues give the Landé interval as a Bohr frequency. -/
theorem landeBohr [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)
    (p : PlanckConstant) (A : ℝ) (t : Term) {l u : ℕ} (hu : u = l + 2)
    (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (hl : (op q).op x = (spinOrbitEnergy A t l : ℂ) • x.val)
    (hh : (op q).op y = (spinOrbitEnergy A t u : ℂ) • y.val) :
    (bohrFrequency q x y p : Quantity Frequency).value = A * (u / 2 : ℝ) / p.h := by
  rw [← gapFrequency, transitionEnergy_of_eigen q x y hx hy hl hh]
  exact lande_frequency_interval p A t hu

/-- Successive multipole corrections to a Bohr frequency scale by the radial ratio. -/
theorem attenuatedLine [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)
    (p : PlanckConstant) (u : UnitScale) (l : ℕ) (r R : Quantity (base .length)) :
    toUnits u (AdditionTheorem.attenuation (l + 1) r R • bohrFrequency q x y p) =
      toUnits u r / toUnits u R *
        toUnits u (AdditionTheorem.attenuation l r R • bohrFrequency q x y p) := by
  rw [AdditionTheorem.attenuation_succ, toUnits_smul, toUnits_smul,
    ← sameDimRatio_in_units, sameDimRatio_value]
  ring

/-- A forbidden action reading excludes both the coupling and the tensor component. -/
theorem forbiddenTensor {a b : ℕ} (p : PlanckConstant) (u : UnitScale)
    (i : ProductIndex a b) (j : CoupledIndex a b)
    (T : WignerEckart.SphericalTensor a b (spin a b j.1))
    (h : toUnits u (coupledAction p j) ≠
      toUnits u (magneticAction p (weight a i.1)) + toUnits u (magneticAction p (weight b i.2))) :
    cgMatrix a b i j = 0 ∧ T.component i.2 j.2 i.1 = 0 := by
  refine ⟨forbidden_units p i j u h, WignerEckart.magnetic_selection_rule T j.2 i ?_⟩
  intro hw
  apply h
  rw [coupledAction, hw, magneticAction_add, toUnits_add]

/-- Outside the adjacent rotor branches a strength-proportional coupling gives no transfer. -/
theorem darkRotor {N : ℕ} (p : PlanckConstant) (ρ : Quantity (-Energy)) (hρ : 0 < ρ.value)
    (scale : Quantity Energy) (B kT : ℝ) (d : Fin N → ℝ) (i j : Fin N)
    (a : i.val ≠ j.val + 1) (b : j.val ≠ i.val + 1) :
    goldenFrequency p ρ (DipoleSelection.strength B kT d i j • scale) = 0 := by
  rw [goldenFrequency_eq_zero_iff p hρ, (DipoleSelection.forbidden B kT d i j a b).2,
    zero_smul]

/-- The reference energy of a stationary two-orbital system centers a Davydov doublet. -/
theorem stationaryDoublet (δ t : ℝ) :
    ∃ s : ElectronicStructure.FiniteBasisSystem 1 1,
      ElectronicStructure.Stationary s ∧
      ∃ a b : ℝ, (a + b) / 2 = -1 ∧ |a - b| = 2 * |t * δ| ∧
        ∀ z : ℂ, (DegeneratePerturbation.twoOrbitalHamiltonian
          (ElectronicStructure.referenceEnergy s) δ t - z • 1).det =
            (a - z) * (b - z) := by
  obtain ⟨s, hs, he, _⟩ := ElectronicStructure.twoOrbital
  refine ⟨s, hs, -1 + t * δ, -1 - t * δ, by ring,
    ExcitonCoupling.davydov_splitting _ _, fun z => ?_⟩
  rw [he]
  exact (DegeneratePerturbation.two_orbital_determinant (-1) δ t z).2

/-- The Löwdin transform takes independent trial columns to an orthonormal Ritz frame. -/
theorem lowdinFrame {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ)
    (hb : Function.Injective B.mulVec) :
    ∃ P : HylleraasUndheimMacDonald.TrialFrame ℂ (Fin n) (Fin m),
      P.columns = B * LowdinOrthogonalization.inverseSqrt
        (HylleraasUndheimMacDonald.overlap_posDef B hb) := by
  have h := HylleraasUndheimMacDonald.overlap_posDef B hb
  refine ⟨⟨B * LowdinOrthogonalization.inverseSqrt h, ?_⟩, rfl⟩
  rw [Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using LowdinOrthogonalization.inverseSqrt_orthogonalizes h

/-- A complex spectral shift bounds both quadratures of an overlap with a trial state. -/
theorem shiftedOverlap (A : DenselyDefinedSymmetricOp H) (x : A.domain) (v : H)
    {z : ℂ} (hz : z.im ≠ 0) :
    (inner ℂ x.val v).re ^ 2 + (inner ℂ x.val v).im ^ 2 ≤
      (|z.im|⁻¹ * ‖A.shift z x‖) ^ 2 * ‖v‖ ^ 2 := by
  exact (inner_quadratic_le x.val v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (A.inverse_bound hz x) 2) (sq_nonneg _))

omit [CompleteSpace H] in
/-- A Kramers partner is dark for a coupling proportional to the squared overlap. -/
theorem darkPartner (T : H →ₗ⋆[ℂ] H) (ht : KramersDegeneracy.ReversesInner T)
    (hs : ∀ x, T (T x) = -x) (v : H) (p : PlanckConstant) (ρ : Quantity (-Energy))
    (hρ : 0 < ρ.value) (scale : Quantity Energy) :
    goldenFrequency p ρ (‖inner ℂ v (T v)‖ ^ 2 • scale) = 0 := by
  rw [goldenFrequency_eq_zero_iff p hρ, KramersDegeneracy.partner_orthogonal T ht hs,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_smul]

/-- Signed transition power from initial state `x` to final state `y` equals
`h * bohrFrequency * rate`, with `transitionEnergy q x y = E_y - E_x`.
For `rate.value ≥ 0`, an upward transition (`E_y > E_x`) absorbs power, positive when the
rate is positive. For downward emission (`E_y < E_x`), the gap is negative, so negating
the product gives nonnegative radiated power. -/
theorem transitionPower [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)
    (p : PlanckConstant) (rate : Quantity Frequency) :
    (Quantity.cast (e := Power) (by dim_eq) (transitionEnergy q x y * rate)).value =
      p.h * (bohrFrequency q x y p).value * rate.value := by
  rw [bohr_relation q x y p]
  chemlib_units

section

open Chemlib.Bridges.SpectralLines
variable [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

/-- Shifting the energy origin preserves the ordering above a ground state. -/
theorem shiftedMinimum (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (h : rayleigh q x = energyLowerBound q) (e : Quantity Energy) :
    (shiftedEnergy q x e).value ≤ (shiftedEnergy q y e).value := by
  rw [shiftedEnergy_eq q x hx, shiftedEnergy_eq q y hy]
  exact sub_le_sub (ground_minimizes q x y hy h) (le_refl e.value)

/-- The line back to a minimizing state has nonpositive signed frequency. -/
theorem returnLine (p : PlanckConstant) (h : rayleigh q x = energyLowerBound q) (hy : y.val ≠ 0) :
    (bohrFrequency q y x p).value ≤ 0 := by
  rw [reverse q x y p]
  exact neg_nonpos.mpr (from_ground q x y p h hy)

/-- A closed sequence of three transitions has zero net frequency. -/
theorem closedLines (p : PlanckConstant) (z : (op q).domain) :
    (bohrFrequency q x y p).value + (bohrFrequency q y z p).value +
      (bohrFrequency q z x p).value = 0 := by
  rw [combination q x y p z, reverse q x z p, add_neg_cancel]

end

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.QuantumChemistry.QuantumSpectroscopySynthesis
