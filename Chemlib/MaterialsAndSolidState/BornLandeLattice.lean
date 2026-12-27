/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Meta.SimpSets
public import Chemlib.Thermodynamics.LegendreStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Born-Lande energy of an ionic lattice

The energy per ion pair combines point-charge Coulomb attraction (with a fixed
Madelung sum in nearest-neighbour units) and a fitted inverse-power repulsion.
Covalency, dispersion, zero-point motion and polarization are omitted.
See C. Kittel, Introduction to Solid State Physics, 8th ed. (2005), Ch. 3.

At fixed lattice shape the volume per ion pair is c * r^3, where r is the
nearest-neighbour distance. The conventional rocksalt cell has edge 2 * r and
contains four ion pairs, so c = 2. At equilibrium spacing s, the denominator
of the rocksalt bulk modulus is 18 * s^4 in Gaussian units and
18 * (4 * pi * eps) * s^4 in SI, where eps is the vacuum permittivity.

cohesiveEnergy gives the molar potential energy relative to separated ions.
Its value is negative for the bound lattice at equilibrium.

## Physical scope

At fixed lattice geometry, point charges interact through a Madelung attraction and a single
inverse-power repulsion. The equilibrium results assume a repulsive exponent greater than one.
-/

@[expose] public section

namespace Chemlib.MaterialsAndSolidState.BornLandeLattice

noncomputable section

open Set
open scoped Topology

/-- M is the Madelung constant, z the signed valence and e the charge unit. -/
def coulombCoefficient (M z e eps : ℝ) : ℝ := M * z ^ 2 * e ^ 2 / (4 * Real.pi * eps)

/-- Potential energy of one ion pair at separation r. -/
def potential (A B n r : ℝ) : ℝ := -A / r + B / r ^ n

/-- Stationary spacing for the attractive and repulsive inverse powers. -/
def equilibriumSpacing (A B n : ℝ) : ℝ := (n * B / A) ^ (n - 1)⁻¹

/-- Equilibrium molar energy expressed in terms of the measured spacing. -/
def cohesiveEnergy (NA M z e eps n r : ℝ) : ℝ :=
  -(NA * M * z ^ 2 * e ^ 2) / (4 * Real.pi * eps * r) * (1 - 1 / n)

/-- Volume per ion pair at nearest-neighbor spacing `r`. -/
def pairVolume (c r : ℝ) : ℝ := c * r ^ 3

/-- Pressure along a uniform dilation, computed as -dU/dV. -/
def pressure (A B n c r : ℝ) : ℝ := -deriv (potential A B n) r / deriv (pairVolume c) r

/-- Isothermal bulk modulus along the same dilation, computed as -V dP/dV. -/
def bulkModulus (A B n c r : ℝ) : ℝ :=
  -pairVolume c r * deriv (pressure A B n c) r / deriv (pairVolume c) r

variable {A B n r : ℝ}

/-- Differentiate the attractive and repulsive terms with respect to spacing. -/
theorem potential_hasDerivAt (A B n : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (potential A B n)
      ((A * r ^ (n - 1) - n * B) / (r ^ (n - 1) * r ^ 2)) r := by
  have hd := ((hasDerivAt_const r (-A)).div (hasDerivAt_id r) hr.ne').add
    ((hasDerivAt_const r B).div (Real.hasDerivAt_rpow_const (p := n) (Or.inl hr.ne'))
      (Real.rpow_pos_of_pos hr n).ne')
  apply hd.congr_deriv
  simp only [id_eq, Real.rpow_sub_one hr.ne']
  field_simp [hr.ne', (Real.rpow_pos_of_pos hr n).ne']
  ring

variable (hA : 0 < A) (hB : 0 < B) (hn : 1 < n)

include hA hB hn

/-- The equilibrium spacing is positive. -/
theorem equilibriumSpacing_pos : 0 < equilibriumSpacing A B n := by
  have : 0 < n := zero_lt_one.trans hn
  unfold equilibriumSpacing
  positivity

/-- The equilibrium spacing satisfies the force balance power law. -/
theorem equilibriumSpacing_power : (equilibriumSpacing A B n) ^ (n - 1) = n * B / A := by
  have : 0 < n := zero_lt_one.trans hn
  exact Real.rpow_inv_rpow (by positivity) (sub_pos.mpr hn).ne'

private theorem forceBalance :
    A * equilibriumSpacing A B n ^ (n - 1) = n * B := by
  rw [equilibriumSpacing_power hA hB hn]
  field_simp

/-- Among positive spacings only the equilibrium spacing is stationary. -/
theorem stationary_iff_eq_equilibrium (hr : 0 < r) :
    deriv (potential A B n) r = 0 ↔ r = equilibriumSpacing A B n := by
  rw [(potential_hasDerivAt A B n hr).deriv, div_eq_zero_iff]
  have hd : r ^ (n - 1) * r ^ 2 ≠ 0 := by positivity
  rw [or_iff_left hd, sub_eq_zero, ← forceBalance hA hB hn, mul_right_inj' hA.ne']
  exact Real.rpow_left_inj hr.le (equilibriumSpacing_pos hA hB hn).le (sub_pos.mpr hn).ne'

/-- Force balance fixes the repulsive contribution to the equilibrium energy. -/
theorem equilibrium_repulsion :
    B = A * equilibriumSpacing A B n ^ (n - 1) / n := by
  rw [forceBalance hA hB hn]
  field_simp [(zero_lt_one.trans hn).ne']

/-- The equilibrium spacing strictly minimizes the potential on positive spacings. -/
theorem equilibrium_strict_global_min (hr : 0 < r) (hne : r ≠ equilibriumSpacing A B n) :
    potential A B n (equilibriumSpacing A B n) < potential A B n r := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have balance : A * s ^ (n - 1) = n * B := forceBalance hA hB hn
  rcases lt_or_gt_of_ne hne with h | h
  · have dec : StrictAntiOn (potential A B n) (Icc r s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      · exact fun x hx => (potential_hasDerivAt A B n
            (hr.trans_le hx.1)).continuousAt.continuousWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hxpos := hr.trans hx.1
      rw [(potential_hasDerivAt A B n hxpos).deriv, ← balance]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hxpos.le hx.2 (sub_pos.mpr hn)) hA)) (by positivity)
    exact dec (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  · have inc : StrictMonoOn (potential A B n) (Icc s r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      · exact fun x hx => (potential_hasDerivAt A B n
            (hs.trans_le hx.1)).continuousAt.continuousWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hxpos := hs.trans hx.1
      rw [(potential_hasDerivAt A B n hxpos).deriv, ← balance]
      exact div_pos (sub_pos.mpr (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow hs.le hx.1 (sub_pos.mpr hn)) hA)) (by positivity)
    exact inc (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

/-- Evaluate the pair potential at its minimum. -/
theorem equilibrium_energy :
    potential A B n (equilibriumSpacing A B n) =
      -A / equilibriumSpacing A B n * (1 - 1 / n) := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  change -A / s + B / s ^ n = -A / s * (1 - 1 / n)
  have hb : B = A * (s ^ n / s) / n := by
    rw [← Real.rpow_sub_one hs.ne']
    exact equilibrium_repulsion hA hB hn
  rw [hb]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs n).ne', (zero_lt_one.trans hn).ne']
  ring

omit hA hB hn in
/-- The molar equilibrium energy obeys the Born–Landé formula. -/
theorem bornLande_molar_energy (NA M z e eps : ℝ)
    (hC : 0 < coulombCoefficient M z e eps) (hB : 0 < B) (hn : 1 < n) :
    let A := coulombCoefficient M z e eps
    let s := equilibriumSpacing A B n
    NA * potential A B n s = cohesiveEnergy NA M z e eps n s := by
  dsimp only
  rw [equilibrium_energy hC hB hn]
  unfold cohesiveEnergy coulombCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Compute the derivative of the potential slope at equilibrium. -/
theorem equilibrium_curvature_hasDerivAt :
    let s := equilibriumSpacing A B n
    HasDerivAt (deriv (potential A B n)) ((n - 1) * A / s ^ 3) s := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have hp := Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl hs.ne')
  have hd := (((hp.const_mul A).sub_const (n * B)).div (hp.mul (hasDerivAt_pow 2 s))
    (show s ^ (n - 1) * s ^ 2 ≠ 0 by positivity))
  apply (hd.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hs] with x hx
    exact (potential_hasDerivAt A B n hx).deriv
  · change _ = (n - 1) * A / s ^ 3
    simp only [Pi.mul_apply, show A * s ^ (n - 1) = n * B from forceBalance hA hB hn, sub_self,
      zero_mul, sub_zero, Real.rpow_sub_one hs.ne' (n - 1)]
    field_simp [hs.ne', (Real.rpow_pos_of_pos hs (n - 1)).ne']

/-- The positive curvature at equilibrium gives mechanical stability. -/
theorem equilibrium_curvature_pos :
    0 < deriv (deriv (potential A B n)) (equilibriumSpacing A B n) := by
  rw [(equilibrium_curvature_hasDerivAt hA hB hn).deriv]
  exact div_pos (mul_pos (sub_pos.mpr hn) hA) (pow_pos (equilibriumSpacing_pos hA hB hn) _)

omit hA hB hn in
private theorem volume_deriv (c : ℝ) : deriv (pairVolume c) = fun x => 3 * c * x ^ 2 := by
  funext x
  have hd := ((hasDerivAt_pow 3 x).const_mul c).deriv
  change deriv (fun y => c * y ^ 3) x = _
  rw [hd]
  norm_num
  ring

/-- The equilibrium bulk modulus follows from the potential curvature. -/
theorem equilibrium_bulkModulus {c : ℝ} (hc : 0 < c) :
    let s := equilibriumSpacing A B n
    bulkModulus A B n c s = (n - 1) * A / (9 * c * s ^ 4) := by
  let s := equilibriumSpacing A B n
  have hs : 0 < s := equilibriumSpacing_pos hA hB hn
  have hz : deriv (potential A B n) s = 0 :=
    (stationary_iff_eq_equilibrium hA hB hn hs).mpr rfl
  have hd := (equilibrium_curvature_hasDerivAt hA hB hn).neg.div
    ((hasDerivAt_pow 2 s).const_mul (3 * c)) (show 3 * c * s ^ 2 ≠ 0 by positivity)
  change -pairVolume c s * deriv (pressure A B n c) s / deriv (pairVolume c) s = _
  have hp : pressure A B n c = -deriv (potential A B n) / (fun y => 3 * c * y ^ 2) := by
    funext x
    simp only [pressure, volume_deriv, Pi.div_apply, Pi.neg_apply]
  rw [show equilibriumSpacing A B n = s from rfl] at hd
  rw [hp, hd.deriv, volume_deriv]
  simp only [Pi.neg_apply, hz, neg_zero, zero_mul, sub_zero, pairVolume]
  change _ = (n - 1) * A / (9 * c * s ^ 4)
  field_simp [hs.ne', hc.ne']
  ring

/-- The equilibrium bulk modulus is positive. -/
theorem equilibrium_bulkModulus_pos {c : ℝ} (hc : 0 < c) :
    0 < bulkModulus A B n c (equilibriumSpacing A B n) := by
  rw [equilibrium_bulkModulus hA hB hn hc]
  have := equilibriumSpacing_pos hA hB hn
  exact div_pos (mul_pos (sub_pos.mpr hn) hA) (by positivity)

omit hA hB hn

/-- Equilibrium bulk modulus in SI for rocksalt, with volume 2 * r^3 per ion pair. -/
theorem rocksalt_bulkModulus (M z e eps : ℝ) (hC : 0 < coulombCoefficient M z e eps)
    (hB : 0 < B) (hn : 1 < n) :
    let A := coulombCoefficient M z e eps
    let s := equilibriumSpacing A B n
    bulkModulus A B n 2 s =
      (n - 1) * M * z ^ 2 * e ^ 2 / (18 * (4 * Real.pi * eps) * s ^ 4) := by
  dsimp only
  rw [equilibrium_bulkModulus hC hB hn (by norm_num : (0 : ℝ) < 2)]
  unfold coulombCoefficient
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Linear dependence on M at fixed equilibrium spacing and Born exponent. -/
theorem cohesiveEnergy_madelung_scale (k NA M z e eps n r : ℝ) :
    cohesiveEnergy NA (k * M) z e eps n r = k * cohesiveEnergy NA M z e eps n r := by
  unfold cohesiveEnergy
  ring

/-- Quadratic dependence on valence at fixed equilibrium spacing and Born exponent. -/
theorem cohesiveEnergy_charge_scale (k NA M z e eps n r : ℝ) :
    cohesiveEnergy NA M (k * z) e eps n r = k ^ 2 * cohesiveEnergy NA M z e eps n r := by
  unfold cohesiveEnergy
  ring

/-! ## Independent ionic valences and relaxation at fixed repulsion -/

/-- Coulomb strength for independent positive valence magnitudes. -/
def ionicCoefficient (M zp zm e eps : ℝ) : ℝ :=
  M * (zp * zm) * e ^ 2 / (4 * Real.pi * eps)

/-- Born–Landé molar energy parameterized by the measured equilibrium spacing. -/
def ionicCohesiveEnergy (NA M zp zm e eps n r : ℝ) : ℝ :=
  -(NA * M * (zp * zm) * e ^ 2) / (4 * Real.pi * eps * r) * (1 - 1 / n)

/-- The symmetric coefficient recovers the original potential and equilibrium
spacing by substitution, and the two molar expressions coincide. -/
theorem ionic_symmetric (NA M z e eps n r : ℝ) :
    ionicCoefficient M z z e eps = coulombCoefficient M z e eps ∧
    ionicCohesiveEnergy NA M z z e eps n r = cohesiveEnergy NA M z e eps n r := by
  simp [ionicCoefficient, coulombCoefficient, ionicCohesiveEnergy, cohesiveEnergy, sq]

/-- Independent valences determine a unique positive minimizer and the molar
energy obtained by eliminating the repulsion coefficient at that minimum. -/
theorem ionic_bornLande {M zp zm e eps : ℝ} (NA : ℝ) (hM : 0 < M)
    (hp : 0 < zp) (hm : 0 < zm) (he : 0 < e) (hε : 0 < eps) (hB : 0 < B) (hn : 1 < n) :
    let C := ionicCoefficient M zp zm e eps
    let s := equilibriumSpacing C B n
    0 < s ∧ (∀ r > 0, deriv (potential C B n) r = 0 ↔ r = s) ∧
      (∀ r > 0, r ≠ s → potential C B n s < potential C B n r) ∧
      NA * potential C B n s = ionicCohesiveEnergy NA M zp zm e eps n s := by
  have hC : 0 < ionicCoefficient M zp zm e eps := by unfold ionicCoefficient; positivity
  refine ⟨equilibriumSpacing_pos hC hB hn, fun _ => stationary_iff_eq_equilibrium hC hB hn,
    fun _ => equilibrium_strict_global_min hC hB hn, ?_⟩
  rw [equilibrium_energy hC hB hn]
  unfold ionicCoefficient ionicCohesiveEnergy
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- With spacing held fixed, the Madelung and two valence multipliers
enter linearly and independently. -/
theorem ionic_fixed_spacing_scale (a p m NA M zp zm e eps n r : ℝ) :
    ionicCohesiveEnergy NA (a * M) (p * zp) (m * zm) e eps n r =
      (a * p * m) * ionicCohesiveEnergy NA M zp zm e eps n r := by
  unfold ionicCohesiveEnergy
  ring

/-- At fixed repulsion, multiplying the attraction by `q` changes the spacing
by the inverse power `q^(-1/(n-1))`. -/
theorem equilibriumSpacing_scale {q : ℝ} (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (hn : 1 < n) :
    equilibriumSpacing (q * A) B n = equilibriumSpacing A B n / q ^ (n - 1)⁻¹ := by
  have : 0 < n := zero_lt_one.trans hn
  unfold equilibriumSpacing
  rw [div_mul_eq_div_div_swap, Real.div_rpow (by positivity) hq.le]

/-- The actual minimum energy per pair scales with exponent `n/(n-1)`. -/
theorem equilibrium_energy_scale {q : ℝ} (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (hn : 1 < n) :
    potential (q * A) B n (equilibriumSpacing (q * A) B n) =
      q ^ (n / (n - 1)) * potential A B n (equilibriumSpacing A B n) := by
  rw [equilibrium_energy (mul_pos hq hA) hB hn, equilibrium_energy hA hB hn,
    equilibriumSpacing_scale hq hA hB hn, show n / (n - 1) = 1 + (n - 1)⁻¹ by
      field_simp [(sub_pos.mpr hn).ne']
      ring, Real.rpow_add hq, Real.rpow_one, div_div_eq_mul_div]
  ring

/-- At fixed `B`, apply the relaxation laws simultaneously to changes in
Madelung constant and both valences. Set `a = 1` for charge changes alone. -/
theorem ionic_fixed_repulsion_scale {a p m M zp zm e eps : ℝ} (NA : ℝ)
    (ha : 0 < a) (hp : 0 < p) (hm : 0 < m) (hC : 0 < ionicCoefficient M zp zm e eps)
    (hB : 0 < B) (hn : 1 < n) :
    let C := ionicCoefficient M zp zm e eps
    let C' := ionicCoefficient (a * M) (p * zp) (m * zm) e eps
    let q := a * p * m
    equilibriumSpacing C' B n = equilibriumSpacing C B n / q ^ (n - 1)⁻¹ ∧
      NA * potential C' B n (equilibriumSpacing C' B n) =
        q ^ (n / (n - 1)) * (NA * potential C B n (equilibriumSpacing C B n)) := by
  intro C C' q
  have hq : 0 < q := mul_pos (mul_pos ha hp) hm
  have hc : C' = q * C := by unfold C' C q ionicCoefficient; ring
  rw [hc, equilibrium_energy_scale hq hC hB hn, equilibriumSpacing_scale hq hC hB hn,
    mul_left_comm NA]
  exact ⟨rfl, rfl⟩

open Chemlib.Foundations.Premises

/-- At equilibrium a positive sample releases energy on lattice formation. -/
theorem sample_equilibrium_energy_neg (sample : PositiveAmount) {NA A B n : ℝ}
    (hNA : 0 < NA) (hA : 0 < A) (hB : 0 < B) (hn : 1 < n) :
    sample.n * (NA * potential A B n (equilibriumSpacing A B n)) < 0 := by
  rw [equilibrium_energy hA hB hn]
  have hs := equilibriumSpacing_pos hA hB hn
  have hf : 0 < 1 - 1 / n := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn)).mpr hn)
  exact mul_neg_of_pos_of_neg sample.n_pos (mul_neg_of_pos_of_neg hNA
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr hA) hs) hf))

end

/-- Equal charge magnitudes give the symmetric Coulomb coefficient. -/
@[chemlib_simp]
theorem ionicCoefficient_symmetric (M z e eps : ℝ) :
    ionicCoefficient M z z e eps = coulombCoefficient M z e eps := by
  simp [ionicCoefficient, coulombCoefficient, sq]

/-- Equal charge magnitudes recover the symmetric molar cohesive energy. -/
@[chemlib_simp]
theorem ionicCohesiveEnergy_symmetric (NA M z e eps n r : ℝ) :
    ionicCohesiveEnergy NA M z z e eps n r = cohesiveEnergy NA M z e eps n r :=
  (ionic_symmetric NA M z e eps n r).2

noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Pair volume at separation r with geometric factor c. -/
def cellVolume (c : ℝ) (r : Quantity (base .length)) :
    Quantity Volume :=
  Quantity.cast (by dim_eq)
    (c • (r * r * r))

/-- Cell volume is proportional to the cube of the lattice spacing. -/
@[chemlib_simp] theorem cellVolume_value
    (c : ℝ) (r : Quantity (base .length)) :
    (cellVolume c r).value =
      pairVolume c r.value := by
  unfold cellVolume
  unfold pairVolume
  chemlib_units

/-- Cell volume transforms coherently under a change of units. -/
@[chemlib_simp] theorem cellVolume_toUnits
    (u : UnitScale) (c : ℝ) (r : Quantity (base .length)) :
    toUnits u (cellVolume c r) =
      c * (toUnits u r * toUnits u r * toUnits u r) := by
  simp only [cellVolume, toUnits_cast, toUnits_smul, toUnits_mul]

end

end Chemlib.MaterialsAndSolidState.BornLandeLattice
