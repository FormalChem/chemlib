/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.ChemicalPotential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Electrochemical potential, Galvani potential differences and Donnan equilibrium

For a species `i` carrying charge number `z_i` in an electrostatic potential `phi`, the
electrochemical potential is `muTilde_i = mu_i + z_i F phi`. At local equilibrium inside a
single conducting phase this quantity is uniform, so its gradient vanishes and the chemical
potential gradient is exactly balanced by the electric force, `grad mu = - z_i F grad phi =
z_i F E` where `E = - grad phi` is the electric field. Across an interface between two
phases, equality of the electrochemical potentials of one ionic species determines the Galvani
potential difference `phi_2 - phi_1 = (mu_1 - mu_2) / (z F)`.

For ideal solutions the chemical potential is `mu = mu0 + R T log a`. Taking the same
standard chemical potential on both sides of the interface and imposing equilibrium yields
the Donnan distribution law `a_2 / a_1 = exp (z F (phi_1 - phi_2) / (R T))`. Adding one
constant to the electrostatic potential of every phase shifts no electrochemical potential
difference and no equilibrium composition, so only measurable potential differences carry
physical content.

The model assumes local equilibrium with a well-defined electrostatic potential per phase
and treats ideal or non-ideal chemical potentials as given. Space charge in the interfacial
region and the structure of the double layer are excluded; the gauge statement concerns
measurable differences only.

## ModelAssumptions

- **Dimensions and positivity**: The gas constant `R` (J mol⁻¹ K⁻¹), temperature `T` (K),
  Faraday constant `F` (C mol⁻¹) and dimensionless activities `a1, a2` are positive. The
  signed charge number `z` is nonzero. Both `mu0` and `z F phi` are molar energies (J mol⁻¹)
  when the phase potential `phi` is in volts.
- **Model choices**: `idealElectrochem` adds electrical work to
  `ChemicalPotential.chemicalPotential`. The two bulk phases share a standard potential
  `mu0` and temperature. Equality of the two electrochemical potentials fixes both the
  Donnan activity ratio and the Galvani potential difference.
- **Validity window**: The equilibrium law applies to one exchangeable ion in two phases
  with well-defined bulk potentials. It imposes no numerical bound on the potential drop
  and resolves neither interfacial space charge nor the electrical double layer.
- **Failure modes**: Distinct standard potentials introduce an extra term in the log ratio.
  Without equilibrium the activities need not follow the Donnan law. A neutral species
  cannot determine the potential drop. Common shifts still preserve potential differences.
- **Prerequisite structure**: `IsIdealElectrochemEquilibrium` is a predicate with seven
  fields. `R_pos`, `T_pos`, `F_pos`, `z_ne`, `a1_pos` and `a2_pos` constrain the parameters.
  `balance` equates the ideal electrochemical potentials of the two phases.
-/
@[expose] public section
namespace Chemlib.Electrochemistry.ElectrochemicalPotential

open Chemlib.Thermodynamics

open Chemlib.Foundations.Premises (GasConstant ThermalState)

noncomputable section

/-- Electrochemical potential `muTilde = mu + z F phi` of one species at one position. -/
def electrochem (mu z F phi : ℝ) : ℝ := mu + z * F * phi

/-- Electrochemical potential as a function of position, from a chemical potential field
`mu` and an electrostatic potential field `phi`. -/
def electrochemFun (mu phi : ℝ → ℝ) (z F : ℝ) (p : ℝ) : ℝ := mu p + z * F * phi p

/-- Galvani potential difference implied by equilibrium of one ionic species:
`(mu_1 - mu_2) / (z F)`. -/
def galvaniDrop (mu1 mu2 z F : ℝ) : ℝ := (mu1 - mu2) / (z * F)

/-- Donnan activity ratio `a_2 / a_1` across an interface at electrostatic potentials
`phi_1` and `phi_2`. -/
def donnanRatio (z F R T phi1 phi2 : ℝ) : ℝ :=
  Real.exp (z * F * (phi1 - phi2) / (R * T))

/-- Activity in phase two produced by Donnan equilibrium from the activity `a1` in phase
one. -/
def donnanConcentration (a1 z F R T phi1 phi2 : ℝ) : ℝ :=
  a1 * donnanRatio z F R T phi1 phi2

/-- Electrochemical potential of an ion at activity `a` in the common standard state. -/
def idealElectrochem (mu0 R T a z F phi : ℝ) : ℝ :=
  electrochem (ChemicalPotential.chemicalPotential mu0 R T a) z F phi

/-- Two phases in electrochemical equilibrium for one ideal ionic species. -/
structure IsIdealElectrochemEquilibrium (mu0 R T z F phi1 phi2 a1 a2 : ℝ) : Prop where
  R_pos : 0 < R
  T_pos : 0 < T
  F_pos : 0 < F
  z_ne : z ≠ 0
  a1_pos : 0 < a1
  a2_pos : 0 < a2
  balance : idealElectrochem mu0 R T a1 z F phi1 = idealElectrochem mu0 R T a2 z F phi2

/-- The positive molar gas constant of the model. -/
def IsIdealElectrochemEquilibrium.toGasConstant {mu0 R T z F phi1 phi2 a1 a2 : ℝ}
    (h : IsIdealElectrochemEquilibrium mu0 R T z F phi1 phi2 a1 a2) : GasConstant :=
  ⟨R, h.R_pos⟩

/-- The absolute temperature and gas constant of the model. -/
def IsIdealElectrochemEquilibrium.toThermalState {mu0 R T z F phi1 phi2 a1 a2 : ℝ}
    (h : IsIdealElectrochemEquilibrium mu0 R T z F phi1 phi2 a1 a2) : ThermalState :=
  ⟨⟨T, h.T_pos⟩, h.toGasConstant⟩

@[chemlib_simp] theorem electrochem_zero_potential (mu z F : ℝ) :
    electrochem mu z F 0 = mu := by
  simp [electrochem]

@[chemlib_simp] theorem electrochem_zero_charge (mu F phi : ℝ) :
    electrochem mu 0 F phi = mu := by
  simp [electrochem]

@[chemlib_simp] theorem galvaniDrop_self (mu z F : ℝ) : galvaniDrop mu mu z F = 0 := by
  simp [galvaniDrop]

@[chemlib_simp] theorem donnanRatio_self (z F R T phi : ℝ) :
    donnanRatio z F R T phi phi = 1 := by
  simp [donnanRatio]

@[gcongr] theorem electrochem_le_electrochem_of_mu_le {mu₁ mu₂ z F phi : ℝ} (h : mu₁ ≤ mu₂) :
    electrochem mu₁ z F phi ≤ electrochem mu₂ z F phi :=
  add_le_add_left h _

/-- The common standard chemical potential cancels from the interphase balance. -/
theorem idealElectrochem_balance_iff (mu0 R T z F phi1 phi2 a1 a2 : ℝ) :
    idealElectrochem mu0 R T a1 z F phi1 = idealElectrochem mu0 R T a2 z F phi2 ↔
      z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2 := by
  unfold idealElectrochem electrochem ChemicalPotential.chemicalPotential
  rw [add_assoc, add_assoc, add_right_inj, add_comm (R * T * _), add_comm (R * T * _)]

/-- Shifting the electrostatic potential of a phase by one constant adds `z F` times that
constant to the electrochemical potential of every species in it. -/
theorem electrochem_shift_phi (mu z F phi c : ℝ) :
    electrochem mu z F (phi + c) = electrochem mu z F phi + z * F * c := by
  unfold electrochem
  ring

/-- A difference of electrochemical potentials taken between two phases with distinct
chemical potentials `mu_1` and `mu_2` is unchanged when both potentials are shifted by a
common constant, because the shift enters both terms equally. -/
theorem electrochem_difference_shift_invariant (mu1 mu2 z F phi1 phi2 c : ℝ) :
    electrochem mu2 z F (phi2 + c) - electrochem mu1 z F (phi1 + c) =
      electrochem mu2 z F phi2 - electrochem mu1 z F phi1 := by
  unfold electrochem
  ring

/-- The Galvani potential difference is antisymmetric under exchange of the two phases. -/
theorem galvaniDrop_antisymm (mu1 mu2 z F : ℝ) :
    galvaniDrop mu1 mu2 z F = - galvaniDrop mu2 mu1 z F := by
  unfold galvaniDrop
  ring

/-- Galvani potential differences are additive across three phases. -/
theorem galvaniDrop_add (mu1 mu2 mu3 z F : ℝ) :
    galvaniDrop mu1 mu3 z F = galvaniDrop mu1 mu2 z F + galvaniDrop mu2 mu3 z F := by
  unfold galvaniDrop
  by_cases h : z * F = 0
  · simp [h]
  · field_simp
    ring

/-- The potential difference that equilibrates one species is unique: any number whose
product with `z F` equals `mu1 - mu2` is the Galvani potential difference. -/
theorem galvaniDrop_unique {mu1 mu2 z F d : ℝ} (hzF : z * F ≠ 0)
    (h : z * F * d = mu1 - mu2) : d = galvaniDrop mu1 mu2 z F := by
  unfold galvaniDrop
  rw [eq_div_iff hzF]
  nlinarith [h]

/-- Equality of electrochemical potentials across an interface gives the Galvani potential
difference `phi2 - phi1 = (mu1 - mu2) / (z F)` for a single ionic species. -/
theorem equilibrium_galvani {mu1 mu2 z F phi1 phi2 : ℝ} (hzF : z * F ≠ 0)
    (h : electrochem mu1 z F phi1 = electrochem mu2 z F phi2) :
    phi2 - phi1 = galvaniDrop mu1 mu2 z F := by
  unfold electrochem at h
  unfold galvaniDrop
  rw [eq_div_iff hzF]
  nlinarith [h]

/-- Conversely, the potential difference `(mu1 - mu2) / (z F)` equilibrates the species, so
the pair of conditions is equivalent whenever `z F` is nonzero. -/
theorem electrochem_eq_iff_galvani {mu1 mu2 z F phi1 phi2 : ℝ} (hzF : z * F ≠ 0) :
    electrochem mu1 z F phi1 = electrochem mu2 z F phi2 ↔
      phi2 - phi1 = galvaniDrop mu1 mu2 z F := by
  constructor
  · exact equilibrium_galvani hzF
  · intro h
    unfold galvaniDrop at h
    rw [eq_div_iff hzF] at h
    unfold electrochem
    nlinarith [h]

/-- At equilibrium the electrochemical potential of a mobile species is uniform within a
conducting phase: if its position derivative vanishes everywhere, its value at any two
points of the phase coincides. -/
theorem uniform_of_zero_gradient {mu phi : ℝ → ℝ} (hmu : Differentiable ℝ mu)
    (hphi : Differentiable ℝ phi) (z F : ℝ)
    (hflat : ∀ x, deriv (electrochemFun mu phi z F) x = 0) (x y : ℝ) :
    electrochemFun mu phi z F y = electrochemFun mu phi z F x := by
  have hdiff : Differentiable ℝ (electrochemFun mu phi z F) := by
    intro x
    unfold electrochemFun
    exact (hmu x).add ((hphi x).const_mul (z * F))
  exact is_const_of_deriv_eq_zero hdiff hflat y x

/-- Uniform electrochemical potential at two positions is equivalent to the chemical
potential difference being exactly compensated by `- z F` times the potential difference. -/
theorem uniform_iff_chemical_compensation (mu phi : ℝ → ℝ) (z F p q : ℝ) :
    electrochemFun mu phi z F q = electrochemFun mu phi z F p ↔
      mu q - mu p = -(z * F * (phi q - phi p)) := by
  unfold electrochemFun
  constructor
  · intro h
    nlinarith [h]
  · intro h
    nlinarith [h]

/-- If the electrostatic potential takes the same value at two positions, uniformity of the
electrochemical potential reduces to uniformity of the chemical potential. -/
theorem uniform_at_constant_phi {mu phi : ℝ → ℝ} {z F p q : ℝ} (hphi : phi p = phi q)
    (h : electrochemFun mu phi z F p = electrochemFun mu phi z F q) : mu p = mu q := by
  unfold electrochemFun at h
  rw [hphi] at h
  linarith

/-- Differentiating the electrochemical potential along a coordinate gives
`mu' + z F phi'`. -/
theorem electrochemFun_hasDerivAt {mu phi : ℝ → ℝ} {mu' phi' p : ℝ}
    (hmu : HasDerivAt mu mu' p) (hphi : HasDerivAt phi phi' p) (z F : ℝ) :
    HasDerivAt (electrochemFun mu phi z F) (mu' + z * F * phi') p := by
  unfold electrochemFun
  exact hmu.add (hphi.const_mul (z * F))

/-- A stationary electrochemical potential balances the chemical and electric driving
forces: `mu' + z F phi' = 0`. -/
theorem equilibrium_gradient_balance {mu phi : ℝ → ℝ} {mu' phi' p : ℝ}
    (hmu : HasDerivAt mu mu' p) (hphi : HasDerivAt phi phi' p) (z F : ℝ)
    (hstat : HasDerivAt (electrochemFun mu phi z F) 0 p) :
    mu' + z * F * phi' = 0 :=
  (electrochemFun_hasDerivAt hmu hphi z F).unique hstat

/-- For an ideal solution the equilibrium condition `z F phi1 + R T log a1 =
z F phi2 + R T log a2` between two phases with a common standard chemical potential gives
the Donnan logarithmic distribution law. -/
theorem donnan_log_ratio {z F R T a1 a2 phi1 phi2 : ℝ} (hR : 0 < R) (hT : 0 < T)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hEq : z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2) :
    Real.log (a2 / a1) = z * F * (phi1 - phi2) / (R * T) := by
  have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
  rw [Real.log_div ha2.ne' ha1.ne', eq_div_iff hRT]
  nlinarith [hEq]

/-- Donnan equilibrium fixes the activity in the second phase: `a2` equals `a1` times the
exponential activity ratio. -/
theorem donnan_equilibrium_composition {z F R T a1 a2 phi1 phi2 : ℝ} (hR : 0 < R)
    (hT : 0 < T) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hEq : z * F * phi1 + R * T * Real.log a1 = z * F * phi2 + R * T * Real.log a2) :
    a2 = donnanConcentration a1 z F R T phi1 phi2 := by
  have hlog := donnan_log_ratio hR hT ha1 ha2 hEq
  have hexp : a2 / a1 = donnanRatio z F R T phi1 phi2 := by
    have h := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos ha2 ha1)] at h
    simpa [donnanRatio] using h
  unfold donnanConcentration
  have h2 : a1 * (a2 / a1) = a2 := by
    field_simp [ne_of_gt ha1]
  calc a2 = a1 * (a2 / a1) := h2.symm
    _ = a1 * donnanRatio z F R T phi1 phi2 := by rw [hexp]

/-- Adding a common constant to the electrostatic potential of both phases leaves the Donnan
activity ratio, hence every equilibrium composition, unchanged. -/
theorem donnanRatio_shift_invariant (z F R T phi1 phi2 c : ℝ) :
    donnanRatio z F R T (phi1 + c) (phi2 + c) = donnanRatio z F R T phi1 phi2 := by
  unfold donnanRatio
  rw [show phi1 + c - (phi2 + c) = phi1 - phi2 by ring]

/-- The same equilibrium fixes the activity, log activity ratio and Galvani drop. -/
theorem donnan_of_idealElectrochemEquilibrium {mu0 R T z F phi1 phi2 a1 a2 : ℝ}
    (h : IsIdealElectrochemEquilibrium mu0 R T z F phi1 phi2 a1 a2) :
    a2 = donnanConcentration a1 z F R T phi1 phi2 ∧
      Real.log (a2 / a1) = z * F * (phi1 - phi2) / (R * T) ∧
      phi2 - phi1 = galvaniDrop (ChemicalPotential.chemicalPotential mu0 R T a1)
        (ChemicalPotential.chemicalPotential mu0 R T a2) z F := by
  have heq := (idealElectrochem_balance_iff mu0 R T z F phi1 phi2 a1 a2).mp h.balance
  exact ⟨donnan_equilibrium_composition h.R_pos h.T_pos h.a1_pos h.a2_pos heq,
    donnan_log_ratio h.R_pos h.T_pos h.a1_pos h.a2_pos heq,
    equilibrium_galvani (mul_ne_zero h.z_ne h.F_pos.ne') h.balance⟩

/-- A unit charge equilibrates across a twofold activity difference at unit scales. -/
theorem isIdealElectrochemEquilibrium_witness :
    ∃ mu0 R T z F phi1 phi2 a1 a2, IsIdealElectrochemEquilibrium mu0 R T z F phi1 phi2 a1 a2 := by
  refine ⟨0, 1, 1, 1, 1, Real.log 2, 0, 1, 2, one_pos, one_pos, one_pos, one_ne_zero,
    one_pos, by norm_num, ?_⟩
  simp [idealElectrochem_balance_iff]

/-- Equal phase potentials preserve the reference concentration. -/
@[chemlib_simp] theorem donnanConcentration_self (s : ThermalState)
    (f : Chemlib.Foundations.Premises.FaradayConstant) (a z phi : ℝ) :
    donnanConcentration a z f.F s.R s.T phi phi = a := by
  rw [donnanConcentration, donnanRatio_self, mul_one]

end

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Molar potential including the electrical work of an ion. -/
def electrochemQ (μ : Quantity MolarEnergy) (z : ℝ)
    (F : Quantity MolarCharge) (V : Quantity ElectricPotential) :
    Quantity MolarEnergy :=
  μ + Quantity.cast (by dim_eq) ((z • F) * V)

/-- SI formula for molar potential including the electrical work of an ion. -/
@[chemlib_simp] theorem electrochemQ_value (μ : Quantity MolarEnergy) (z : ℝ)
    (F : Quantity MolarCharge) (V : Quantity ElectricPotential) :
    (electrochemQ μ z F V).value = electrochem μ.value z F.value V.value := by
  unfold electrochemQ electrochem
  chemlib_simp_all

/-- Coherent readings of the same observable. -/
@[chemlib_simp] theorem toUnits_electrochemQ (u : UnitScale)
    (μ : Quantity MolarEnergy) (z : ℝ)
    (F : Quantity MolarCharge) (V : Quantity ElectricPotential) :
    toUnits u (electrochemQ μ z F V) =
      electrochem (toUnits u μ) z (toUnits u F) (toUnits u V) := by
  unfold electrochemQ electrochem
  chemlib_units

open Chemlib.Foundations

/-- A common positive charge raises the composition-weighted potential at positive bias. -/
theorem electrochemQ_gt {M S : Type*} [Fintype S] [ChemicalMixture M S] (m : M)
    (F : Quantity MolarCharge) (V : Quantity ElectricPotential) (z : ℝ)
    (hz : 0 < z) (hF : 0 < F.value) (hV : 0 < V.value) :
    (∑ i, ChemicalMixture.moleFraction m i * ChemicalMixture.chemPot m i) <
      (electrochemQ (ChemicalMixture.molarGibbsQuantity m) z F V).value := by
  rw [← ChemicalMixture.molarGibbs_eq_sum, electrochemQ_value, electrochem]
  unfold ChemicalMixture.molarGibbsQuantity
  have h : 0 < z * F.value * V.value := by chemlib_pos
  chemlib_thermo

end

end Chemlib.Electrochemistry.ElectrochemicalPotential
