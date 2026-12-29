/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.StatisticalMechanics.ThermodynamicLimit
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Meta.DimEq
public import Chemlib.Meta.SimpSets
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite-range lattice gas with open ends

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

noncomputable section

namespace Chemlib.StatisticalMechanics.LatticeThermodynamicLimit

open Filter Real ThermodynamicLimit
open scoped Topology
open Chemlib.Foundations.Premises Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Translation-invariant interaction, with a hard cutoff and a uniform bound. -/
structure Potential where
  /-- Maximum bond length. -/
  R : ℕ
  /-- Pair energy at distance d. -/
  φ : ℕ → ℝ
  /-- Bound on the magnitude of one bond. -/
  M : ℝ
  /-- No interaction beyond range R. -/
  cutoff : ∀ d, R < d → φ d = 0
  /-- Uniform boundedness. -/
  bounded : ∀ d, |φ d| ≤ M

/-- Binary occupation variables. -/
abbrev Config (n : ℕ) := Fin n → Bool

variable {m n : ℕ}

/-- Occupation, extended by zero outside the box. -/
def occ (s : Config n) (i : ℕ) : ℝ := if h : i < n then if s ⟨i, h⟩ then 1 else 0 else 0

private theorem binary (s : Config n) (i : ℕ) : occ s i = 0 ∨ occ s i = 1 := by
  unfold occ
  split_ifs <;> simp

private theorem left (s : Config m) (t : Config n) (i : ℕ) (hi : i < m) :
    occ (Fin.append s t) i = occ s i := by
  unfold occ
  rw [dite_eq_left (show i < m + n by omega), dite_eq_left hi]
  change (if Fin.append s t (Fin.castAdd n ⟨i, hi⟩) then _ else _) = _
  rw [Fin.append_left]

private theorem right (s : Config m) (t : Config n) (i : ℕ) :
    occ (Fin.append s t) (m + i) = occ t i := by
  unfold occ
  by_cases hi : i < n
  · rw [dite_eq_left (show m + i < m + n by omega), dite_eq_left hi]
    change (if Fin.append s t (Fin.natAdd m ⟨i, hi⟩) then _ else _) = _
    rw [Fin.append_right]
  rw [dite_eq_right (by omega : ¬m + i < m + n), dite_eq_right hi]

/-- Total number of particles. -/
def number (s : Config n) := ∑ i ∈ Finset.range n, occ s i

/-- Concatenation preserves the particle count. -/
theorem number_append (s : Config m) (t : Config n) :
    number (Fin.append s t) = number s + number t := by
  unfold number
  rw [Finset.sum_range_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi => left s t i (Finset.mem_range.mp hi))
    (Finset.sum_congr rfl fun i _ => right s t i)

namespace Potential

variable (v : Potential)

/-- Ruelle constant, counting each bond at its left endpoint. -/
def B := ∑ d ∈ Finset.range v.R, |v.φ (d + 1)|

/-- A cut can affect at most R sites on its left. -/
def boundary := v.R * v.B

/-- Energy assigned to one site. -/
def localEnergy (s : Config n) (i : ℕ) :=
  ∑ d ∈ Finset.range v.R, v.φ (d + 1) * occ s i * occ s (i + (d + 1))

/-- Open-chain pair Hamiltonian. -/
def energy (s : Config n) := ∑ i ∈ Finset.range n, v.localEnergy s i

private theorem local_bound (s : Config n) (i : ℕ) : |v.localEnergy s i| ≤ v.B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rcases binary s i with h | h <;> rcases binary s (i + (d + 1)) with g | g <;>
    simp [h, g]

/-- Ruelle stability for arbitrary signs of the pair potential. -/
theorem stable (s : Config n) : -v.B * n ≤ v.energy s := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    (abs_le.mp (v.local_bound s i)).1
  simpa [energy, mul_comm] using h

private theorem local_diff (s : Config m) (t : Config n) (i : ℕ) (hi : i < m) :
    |v.localEnergy (Fin.append s t) i - v.localEnergy s i| ≤ v.B := by
  unfold localEnergy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [left s t i hi, ← mul_sub]
  rcases binary s i with h | h <;> rcases binary s (i + (d + 1)) with g | g <;>
    rcases binary (Fin.append s t) (i + (d + 1)) with f | f <;> simp [h, g, f]

/-- Only the last min(m,R) sites can acquire extra rightward bonds. -/
theorem energy_split (s : Config m) (t : Config n) :
    |v.energy (Fin.append s t) - (v.energy s + v.energy t)| ≤ v.boundary := by
  have hr (i : ℕ) : v.localEnergy (Fin.append s t) (m + i) = v.localEnergy t i := by
    simp only [localEnergy, Nat.add_assoc, right]
  unfold energy
  rw [Finset.sum_range_add]
  simp only [hr, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  let f := fun i => v.localEnergy (Fin.append s t) i - v.localEnergy s i
  have hz : ∑ i ∈ Finset.range (m - v.R), f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    replace hi := Finset.mem_range.mp hi
    apply sub_eq_zero.mpr
    unfold localEnergy
    apply Finset.sum_congr rfl
    intro d hd
    replace hd := Finset.mem_range.mp hd
    rw [left s t i (by omega), left s t (i + (d + 1)) (by omega)]
  have he := Finset.sum_range_add f (m - v.R) (min m v.R)
  rw [show m - v.R + min m v.R = m by omega, hz, zero_add] at he
  change |∑ i ∈ Finset.range m, f i| ≤ _
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (min m v.R), v.B := by
      apply Finset.sum_le_sum
      intro i hi
      replace hi := Finset.mem_range.mp hi
      exact v.local_diff s t _ (by omega)
    _ ≤ v.boundary := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, boundary]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
        (by unfold B; positivity)

/-- Grand canonical exponent. -/
def exponent (β μ : ℝ) (s : Config n) := β * (μ * number s - v.energy s)

/-- Grand partition function, including the empty configuration. -/
def Z (β μ : ℝ) (n : ℕ) := ∑ s : Config n, exp (v.exponent β μ s)

/-- Every grand partition function is positive. -/
theorem Z_pos (β μ : ℝ) (n : ℕ) : 0 < v.Z β μ n :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

private theorem one_le_Z (β μ : ℝ) (n : ℕ) : 1 ≤ v.Z β μ n := by
  let s : Config n := fun _ => false
  have h : ∀ i, occ s i = 0 := by intro i; simp [occ, s]
  have he : exp (v.exponent β μ s) = 1 := by
    simp [exponent, energy, localEnergy, number, h]
  exact he.ge.trans (Finset.single_le_sum (f := fun x => exp (v.exponent β μ x))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ s))


variable {β : ℝ}

/-- The logarithmic surface correction is bounded in both directions. -/
theorem log_split (hβ : 0 < β) (μ : ℝ) (m n : ℕ) :
    |log (v.Z β μ (m + n)) - log (v.Z β μ m) - log (v.Z β μ n)| ≤
      β * v.boundary := by
  let F := fun p : Config m × Config n => v.exponent β μ (Fin.append p.1 p.2)
  let G := fun p : Config m × Config n => v.exponent β μ p.1 + v.exponent β μ p.2
  have hf : v.Z β μ (m + n) = ∑ p, exp (F p) :=
    (Equiv.sum_comp (Fin.appendEquiv m n) (fun s => exp (v.exponent β μ s))).symm
  have hg (c : ℝ) : exp (c + log (v.Z β μ m) + log (v.Z β μ n)) =
      ∑ p, exp (c + G p) := by
    rw [exp_add, exp_add, exp_log (v.Z_pos ..), exp_log (v.Z_pos ..),
      Fintype.sum_prod_type, mul_assoc]
    simp only [G, exp_add, Z, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have he (p : Config m × Config n) : |F p - G p| ≤ β * v.boundary := by
    unfold F G exponent
    rw [number_append, show ∀ a b c d e : ℝ,
      β * (μ * (a + b) - c) - (β * (μ * a - d) + β * (μ * b - e)) =
        -(β * (c - (d + e))) by intros; ring, abs_neg, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (v.energy_split ..) hβ.le
  apply abs_le.mpr
  constructor
  · rw [show ∀ x y z c : ℝ, -c ≤ x - y - z ↔ -c + y + z ≤ x by
          intros; constructor <;> intro <;> linarith,
        ← exp_le_exp, exp_log (v.Z_pos ..), hf, hg]
    exact Finset.sum_le_sum fun p _ => exp_le_exp.mpr (by linarith [(abs_le.mp (he p)).1])
  rw [show ∀ x y z c : ℝ, x - y - z ≤ c ↔ x ≤ c + y + z by
        intros; constructor <;> intro <;> linarith,
      log_le_iff_le_exp (v.Z_pos ..), hf, hg]
  exact Finset.sum_le_sum fun p _ => exp_le_exp.mpr (by linarith [(abs_le.mp (he p)).2])

/-- Adding one surface allowance makes the log partition function subadditive. -/
def shifted (hβ : 0 < β) (μ : ℝ) : StableSequence where
  F n := log (v.Z β μ n) + β * v.boundary
  subadditive := by
    intro m n
    dsimp
    linarith [(abs_le.mp (v.log_split hβ μ m n)).2]
  C := 0
  stable := by
    intro n
    simp only [neg_zero, zero_mul]
    exact add_nonneg (log_nonneg (v.one_le_Z β μ n)) (by unfold boundary B; positivity)

/-- Infinite-volume reduced pressure. -/
def pressure (hβ : 0 < β) (μ : ℝ) := (v.shifted hβ μ).density

/-- Grand potential per site. -/
def grand (hβ : 0 < β) (μ : ℝ) := -(v.pressure hβ μ / β)

variable (hβ : 0 < β)

include hβ

/-- The surface correction vanishes per site. -/
theorem pressure_limit (μ : ℝ) :
    Tendsto (fun n : ℕ => log (v.Z β μ n) / n) atTop (𝓝 (v.pressure hβ μ)) := by
  have h := (v.shifted hβ μ).tendsto_density.sub
    (tendsto_const_div_atTop_nhds_zero_nat (β * v.boundary))
  simpa only [shifted, add_div, add_sub_cancel_right, sub_zero, pressure] using h

/-- Convergence of finite-volume grand potential densities. -/
theorem grand_limit (μ : ℝ) :
    Tendsto (fun n : ℕ => -(log (v.Z β μ n) / n / β)) atTop (𝓝 (v.grand hβ μ)) :=
  ((v.pressure_limit hβ μ).div_const β).neg

/-- Increasing chemical potential favors every occupied configuration. -/
theorem pressure_monotone : Monotone (v.pressure hβ) := by
  apply density_monotone (v.shifted hβ)
  intro n x y hxy
  apply add_le_add_left
  apply log_le_log (v.Z_pos ..)
  apply Finset.sum_le_sum
  intro s _
  have hn : 0 ≤ number s := by
    apply Finset.sum_nonneg
    intro i _
    rcases binary s i with h | h <;> simp [h]
  unfold exponent
  gcongr

/-- Normalizing each Boltzmann weight gives the finite Hölder inequality. -/
theorem pressure_convex : ConvexOn ℝ Set.univ (v.pressure hβ) := by
  apply density_convex (v.shifted hβ) convex_univ
  intro n
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [shifted, smul_eq_mul]
  let z := a * x + b * y
  let c := a * log (v.Z β x n) + b * log (v.Z β y n)
  have h (s : Config n) : exp (v.exponent β z s) / exp c ≤
      a * (exp (v.exponent β x s) / v.Z β x n) +
      b * (exp (v.exponent β y s) / v.Z β y n) := by
    have e := convexOn_exp.2 (Set.mem_univ (v.exponent β x s - log (v.Z β x n)))
      (Set.mem_univ (v.exponent β y s - log (v.Z β y n))) ha hb hab
    simp only [smul_eq_mul] at e
    rw [show a * (v.exponent β x s - log (v.Z β x n)) +
        b * (v.exponent β y s - log (v.Z β y n)) = v.exponent β z s - c by
          unfold exponent z c
          linear_combination -β * v.energy s * hab,
      exp_sub, exp_sub (v.exponent β x s), exp_sub (v.exponent β y s),
      exp_log (v.Z_pos ..), exp_log (v.Z_pos ..)] at e
    exact e
  have hs := Finset.sum_le_sum (s := Finset.univ) fun s _ => h s
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.sum_div] at hs
  change v.Z β z n / exp c ≤ a * (v.Z β x n / v.Z β x n) +
    b * (v.Z β y n / v.Z β y n) at hs
  rw [div_self (v.Z_pos ..).ne', div_self (v.Z_pos ..).ne', mul_one, mul_one, hab,
    div_le_one (exp_pos _), ← log_le_iff_le_exp (v.Z_pos ..)] at hs
  unfold c z at hs
  linear_combination hs - β * v.boundary * hab

/-- The grand potential decreases with chemical potential. -/
theorem grand_antitone : Antitone (v.grand hβ) :=
  fun _ _ h => neg_le_neg (div_le_div_of_nonneg_right (v.pressure_monotone hβ h) hβ.le)

/-- The grand potential is concave in chemical potential. -/
theorem grand_concave : ConcaveOn ℝ Set.univ (v.grand hβ) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (v.pressure_convex hβ).2 hx hy ha hb hab
  simp only [grand, smul_eq_mul, mul_neg, ← neg_add, ← mul_div_assoc, ← add_div]
  exact neg_le_neg (div_le_div_of_nonneg_right h hβ.le)

end Potential

/-- Chemical potential in multiples of RT. Pair energies are likewise expressed in RT. -/
def reduced (s : ThermalState) (μ : Quantity MolarEnergy) : Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (μ / molarThermalEnergyQuantity s)

/-- Grand potential as a molar energy. -/
def molarGrand (v : Potential) (s : ThermalState) (μ : Quantity MolarEnergy) :
    Quantity MolarEnergy :=
  ⟨v.grand one_pos (reduced s μ).value * (s.R * s.T)⟩

/-- Coherent readings give the same limiting reduced pressure. -/
theorem pressure_in_units (v : Potential) (s : ThermalState) (μ : Quantity MolarEnergy)
    (u : UnitScale) :
    Tendsto (fun n : ℕ =>
      log (v.Z 1 (toUnits u μ / toUnits u (molarThermalEnergyQuantity s)) n) / n)
      atTop (𝓝 (v.pressure one_pos (reduced s μ).value)) := by
  simp only [dimensionless_ratio_unit_invariant]
  exact v.pressure_limit one_pos _

/-- Coherent changes of units commute with the grand potential limit. -/
theorem grand_in_units (v : Potential) (s : ThermalState) (μ : Quantity MolarEnergy)
    (u : UnitScale) :
    Tendsto (fun n : ℕ =>
      -(log (v.Z 1 (toUnits u μ / toUnits u (molarThermalEnergyQuantity s)) n) / n) *
        toUnits u (molarThermalEnergyQuantity s))
      atTop (𝓝 (toUnits u (molarGrand v s μ))) := by
  have h := (pressure_in_units v s μ u).neg.mul_const (toUnits u (molarThermalEnergyQuantity s))
  rw [show toUnits u (molarGrand v s μ) =
      -v.pressure one_pos (reduced s μ).value * toUnits u (molarThermalEnergyQuantity s) by
    change -(v.pressure one_pos (reduced s μ).value / 1) * (s.R * s.T) /
      dimScale u MolarEnergy = _ * (s.R * s.T / dimScale u MolarEnergy)
    rw [div_one, mul_div_assoc]]
  exact h


noncomputable section


open Chemlib.StatisticalMechanics.CanonicalSystem

/-- Open chain of fixed length exchanging particles with a reservoir. -/
structure OpenChain (n : ℕ) where
  /-- Pair potential. -/
  v : Potential
  /-- Bath inverse temperature. -/
  β : ℝ
  /-- Reservoir chemical potential. -/
  μ : ℝ

/-- Sample the effective Hamiltonian E − μN at fixed μ. -/
instance {n : ℕ} : CanonicalEnsemble (OpenChain n) :=
  FinsetEnsemble.ofSpectrum (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty)
    OpenChain.β (fun m (s : Config n) => m.v.energy s - m.μ * number s)

/-- The finite effective Hamiltonian gives precisely the open chain grand sum. -/
@[chemlib_simp] theorem OpenChain.partitionZ {n : ℕ} (m : OpenChain n) :
    CanonicalEnsemble.partitionZ m = m.v.Z m.β m.μ n := by
  change (∑ s : Config n, Real.exp (-m.β * (m.v.energy s - m.μ * number s))) = _
  apply Finset.sum_congr rfl
  intro s _
  rw [Potential.exponent, neg_mul, ← mul_neg, neg_sub]

/-- Log partition per site converges to the pressure of the open chain. -/
theorem canonical_pressure (v : Potential) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    Filter.Tendsto (fun n => Real.log (CanonicalEnsemble.partitionZ
      (OpenChain.mk (n := n) v β μ)) / n) Filter.atTop (nhds (v.pressure hβ μ)) := by
  simp only [OpenChain.partitionZ]
  exact v.pressure_limit hβ μ

/-- Every filling has positive normalized weight for finite bath parameters. -/
theorem OpenChain.weight_pos {n : ℕ} (m : OpenChain n) (s : Config n) :
    0 < Real.exp (m.v.exponent m.β m.μ s) / CanonicalEnsemble.partitionZ m := by
  have := CanonicalEnsemble.partitionZ_pos m
  chemlib_pos

end

end Chemlib.StatisticalMechanics.LatticeThermodynamicLimit

end

end
