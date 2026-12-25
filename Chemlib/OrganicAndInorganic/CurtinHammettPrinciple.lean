/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTacticsCore
public import Chemlib.Foundations.Premises
public import Chemlib.Kinetics.ActivatedRateClass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The Curtin-Hammett principle

## Physical scope

Thermal energy, the frequency prefactor and partition sums are positive. Two conformers in rapid
equilibrium feed irreversible product-forming steps. The populations are the
Boltzmann populations of the two ground states, and each product-forming rate is a transition-state
rate constant times its conformer population. Because the transition-state rate constant carries the
exponential of the activation free energy and the population carries the exponential of the ground
state free energy, the product-forming rate of each branch is proportional to the exponential of the
absolute transition-state free energy alone, so the ground-state free energies cancel in the product
ratio. The product ratio is therefore a function of the difference of transition-state free energies
only and is unchanged by any ground-state conformational bias. At finite interconversion rates the
two-conformer populations obey a coupled linear system; taking the integrated population balance
equations as algebraic premises (with positive denominator `kB * IB > 0` for the physical terminal
ratio) determines the terminal product ratio in terms of the finite interconversion rates. At
finite interconversion rates this ratio can differ from the transition-state-only fast-exchange
value (though the two can coincide for special parameter choices), and in the rapid-exchange limit
at fixed rate quotient it converges to the fast-exchange value. Detailed balance fixes
the quotient k12/k21 at the Boltzmann population ratio of B to A. With a shared frequency
prefactor, the limiting product ratio depends only on the transition-state free-energy
difference at fixed positive RT. The model excludes product interconversion and
diffusion-limited association.
-/

@[expose] public section

namespace Chemlib.OrganicAndInorganic.CurtinHammettPrinciple

noncomputable section

open Filter Topology

/-- Transition-state rate constant from the activation free energy `Gts - Gstate`. -/
def rateConstant (A Gts Gstate RT : ℝ) : ℝ := A * Real.exp (-((Gts - Gstate) / RT))

/-- Boltzmann partition sum of two conformer ground states. -/
def partition (GA GB RT : ℝ) : ℝ := Real.exp (-(GA / RT)) + Real.exp (-(GB / RT))

/-- Boltzmann population of a ground state against the partition sum `Z`. -/
def population (Gstate RT Z : ℝ) : ℝ := Real.exp (-(Gstate / RT)) / Z

/-- Product-forming rate of a branch: transition-state rate constant times conformer population. -/
def productRate (A Gts Gstate RT Z : ℝ) : ℝ := rateConstant A Gts Gstate RT * population Gstate RT Z

/-- Product ratio predicted from the transition-state free energies alone. -/
def productRatioFromTS (GtsA GtsB RT : ℝ) : ℝ := Real.exp (-((GtsA - GtsB) / RT))

/-- Rate of change of the population of conformer `A` in the coupled two-conformer system with
interconversion rates `k12`, `k21` and product-formation rates `kA`, `kB`. -/
def fluxA (k12 k21 kA A B : ℝ) : ℝ := -(k12 + kA) * A + k21 * B

/-- Rate of change of the population of conformer `B` in the coupled two-conformer system. -/
def fluxB (k12 k21 kB A B : ℝ) : ℝ := k12 * A - (k21 + kB) * B

/-- Terminal product ratio at finite interconversion rates, obtained from the integrated balance of
the coupled two-conformer system. -/
def terminalRatio (k12 k21 kA kB A0 B0 : ℝ) : ℝ :=
  kA / kB * ((k21 + kB) * A0 + k21 * B0) / (k12 * A0 + (k12 + kA) * B0)

/-- A positive prefactor gives a positive transition-state rate at positive RT. -/
theorem rateConstant_pos {A Gts Gstate RT : ℝ} (hA : 0 < A) (_hRT : 0 < RT) :
    0 < rateConstant A Gts Gstate RT := by
  exact mul_pos hA (Real.exp_pos _)

/-- Each Boltzmann population is positive for positive RT and partition sum. -/
theorem population_pos {Gstate RT Z : ℝ} (_hRT : 0 < RT) (hZ : 0 < Z) :
    0 < population Gstate RT Z := by
  exact div_pos (Real.exp_pos _) hZ

/-- The sum of the two Boltzmann weights is positive at positive RT. -/
theorem partition_pos (GA GB RT : ℝ) (_hRT : 0 < RT) : 0 < partition GA GB RT := by
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Pre-equilibrium population ratio is the Boltzmann factor of the ground-state free-energy
difference. -/
theorem population_ratio {GA GB RT Z : ℝ} (hRT : 0 < RT) (hZ : 0 < Z) :
    population GA RT Z / population GB RT Z = Real.exp (-((GA - GB) / RT)) := by
  unfold population
  rw [div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- Normalization by the positive partition sum gives unit total population. -/
theorem population_normalized {GA GB RT : ℝ} (hRT : 0 < RT) :
    population GA RT (partition GA GB RT) + population GB RT (partition GA GB RT) = 1 := by
  unfold population
  rw [← add_div]
  exact div_self (partition_pos GA GB RT hRT).ne'

/-- The product-forming rate of a branch is proportional to the exponential of the absolute
transition-state free energy: the ground-state free energy cancels. -/
theorem productRate_eq (A Gts Gstate RT Z : ℝ) (_hA : 0 < A) (hRT : 0 < RT)
    (_hZ : 0 < Z) :
    productRate A Gts Gstate RT Z = A * Real.exp (-(Gts / RT)) / Z := by
  unfold productRate rateConstant population
  rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

/-- Curtin-Hammett decomposition: the product ratio is the rate-constant ratio times the Boltzmann
population ratio of the ground states. -/
theorem curtinHammett_formula {A GtsA GtsB GA GB RT Z : ℝ}
    (hA : 0 < A) (hRT : 0 < RT) (hZ : 0 < Z) :
    productRate A GtsA GA RT Z / productRate A GtsB GB RT Z =
      rateConstant A GtsA GA RT / rateConstant A GtsB GB RT * Real.exp (-((GA - GB) / RT)) := by
  rw [← population_ratio hRT hZ]
  unfold productRate
  have hrate : rateConstant A GtsB GB RT ≠ 0 := (rateConstant_pos hA hRT).ne'
  have hpop : population GB RT Z ≠ 0 := (population_pos hRT hZ).ne'
  apply (div_eq_iff (mul_ne_zero hrate hpop)).2
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hrate hpop)]

/-- The product ratio equals the transition-state-only ratio and does not involve the ground-state
free energies. -/
theorem productRatio_eq_ts_only {A GtsA GtsB GA GB RT Z : ℝ}
    (hA : 0 < A) (hRT : 0 < RT) (hZ : 0 < Z) :
    productRate A GtsA GA RT Z / productRate A GtsB GB RT Z = productRatioFromTS GtsA GtsB RT := by
  rw [productRate_eq _ _ _ _ _ hA hRT hZ, productRate_eq _ _ _ _ _ hA hRT hZ,
    div_div_div_cancel_right₀ hZ.ne',
    mul_div_mul_left _ _ hA.ne', ← Real.exp_sub]
  unfold productRatioFromTS
  congr 1
  field_simp
  ring

/-- Detailed balance in the fast-exchange limit: when the forward and reverse interconversion
quotients equal the Boltzmann population ratio of the ground states and each product-forming rate is
the transition-state rate constant of its conformer, the ratio of the two rate constants over the
interconversion quotient is exactly the transition-state-only product ratio. -/
theorem detailedBalance_fastExchangeRatio {A GtsA GtsB GA GB RT Z : ℝ} (hA : 0 < A)
    (hRT : 0 < RT) (hZ : 0 < Z) :
    rateConstant A GtsA GA RT / rateConstant A GtsB GB RT /
        (population GB RT Z / population GA RT Z) = productRatioFromTS GtsA GtsB RT := by
  rw [← productRatio_eq_ts_only hA hRT hZ (GA := GA) (GB := GB),
    curtinHammett_formula hA hRT hZ,
    ← population_ratio hRT hZ]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]

/-- Raising the first barrier strictly lowers the ratio at positive RT. -/
theorem productRatioFromTS_strictAnti {GtsB RT : ℝ} (hRT : 0 < RT) :
    StrictAnti (fun GtsA => productRatioFromTS GtsA GtsB RT) := by
  intro x y hxy
  exact Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right (sub_lt_sub_right hxy _) hRT))

/-- The lower transition state gives the larger product yield. -/
theorem lowerTS_dominates {GtsA GtsB RT : ℝ} (hRT : 0 < RT) (h : GtsA < GtsB) :
    1 < productRatioFromTS GtsA GtsB RT := by
  simpa [productRatioFromTS] using
    (productRatioFromTS_strictAnti (GtsB := GtsB) hRT h)

/-- In the coupled two-conformer system the total conformer population decays at the total
product-formation rate. -/
theorem twoStateFlux_conserved {k12 k21 kA kB : ℝ} {A B : ℝ → ℝ} {t : ℝ}
    (hA : HasDerivAt A (fluxA k12 k21 kA (A t) (B t)) t)
    (hB : HasDerivAt B (fluxB k12 k21 kB (A t) (B t)) t) :
    HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t := by
  convert hA.add hB using 1
  unfold fluxA fluxB
  ring

/-- Integrated balance of the coupled two-conformer system: taking the integrated population
balances (`hA`, `hB`) as algebraic premises for the given initial populations, the terminal
product ratio equals the finite-rate expression. Positive rates and positive integrated
population of B ensure both ratio denominators are positive. -/
theorem fluxBalance_terminalRatio {k12 k21 kA kB A0 B0 IA IB : ℝ}
    (hk12 : 0 < k12) (hk21 : 0 < k21) (hkA : 0 < kA) (hkB : 0 < kB) (hIB : 0 < IB)
    (hA : A0 = (k12 + kA) * IA - k21 * IB) (hB : B0 = -k12 * IA + (k21 + kB) * IB) :
    kA * IA / (kB * IB) = terminalRatio k12 k21 kA kB A0 B0 := by
  unfold terminalRatio
  rw [hA, hB]
  let d := k12 * kB + k21 * kA + kA * kB
  have hnum : (k21 + kB) * ((k12 + kA) * IA - k21 * IB) +
      k21 * (-k12 * IA + (k21 + kB) * IB) = IA * d := by dsimp [d]; ring
  have hden : k12 * ((k12 + kA) * IA - k21 * IB) +
      (k12 + kA) * (-k12 * IA + (k21 + kB) * IB) = IB * d := by dsimp [d]; ring
  have hd : 0 < d :=
    add_pos (add_pos (mul_pos hk12 hkB) (mul_pos hk21 hkA)) (mul_pos hkA hkB)
  rw [hnum, hden]
  field_simp

/-- Fast-exchange limit with detailed balance: when the interconversion quotient equals the
ground-state population ratio and each product-forming rate is the transition-state rate constant of
its conformer, the finite-rate terminal product ratio of the integrated balance tends to the
transition-state-only product ratio. -/
theorem fastExchange_tendsto {A GtsA GtsB GA GB RT Z A0 B0 : ℝ}
    (hA : 0 < A) (hRT : 0 < RT) (hZ : 0 < Z)
    (_hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hAB : 0 < A0 + B0) :
    Tendsto (fun k21 : ℝ =>
        terminalRatio ((population GB RT Z / population GA RT Z) * k21) k21
          (rateConstant A GtsA GA RT) (rateConstant A GtsB GB RT) A0 B0) atTop
      (nhds (productRatioFromTS GtsA GtsB RT)) := by
  let K := population GB RT Z / population GA RT Z
  let kA := rateConstant A GtsA GA RT
  let kB := rateConstant A GtsB GB RT
  have hK : 0 < K := div_pos (population_pos hRT hZ) (population_pos hRT hZ)
  have hkA : 0 < kA := rateConstant_pos hA hRT
  have hkB : 0 < kB := rateConstant_pos hA hRT
  have hsmall (c : ℝ) : Tendsto (fun k : ℝ => c / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum : Tendsto (fun k : ℝ => A0 + B0 + kB * A0 / k) atTop (𝓝 (A0 + B0)) := by
    simpa using (hsmall (kB * A0)).const_add (A0 + B0)
  have hden : Tendsto (fun k : ℝ => K * (A0 + B0) + kA * B0 / k) atTop
      (𝓝 (K * (A0 + B0))) := by
    simpa using (hsmall (kA * B0)).const_add (K * (A0 + B0))
  have hlim := (hnum.const_mul (kA / kB)).div hden (mul_pos hK hAB).ne'
  rw [mul_div_mul_right _ _ hAB.ne'] at hlim
  rw [← detailedBalance_fastExchangeRatio hA hRT hZ (GA := GA) (GB := GB)]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  change kA / kB * (A0 + B0 + kB * A0 / k) / (K * (A0 + B0) + kA * B0 / k) =
    terminalRatio (K * k) k kA kB A0 B0
  have hd : 0 < K * (A0 + B0) + kA * B0 / k :=
    add_pos_of_pos_of_nonneg (mul_pos hK hAB) (div_nonneg (mul_nonneg hkA.le hB0) hk.le)
  have ht : 0 < K * k * A0 + (K * k + kA) * B0 := by
    rw [show K * k * A0 + (K * k + kA) * B0 = K * k * (A0 + B0) + kA * B0 by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hK hk) hAB) (mul_nonneg hkA.le hB0)
  unfold terminalRatio
  apply (div_eq_div_iff hd.ne' ht.ne').2
  field_simp
  ring

/-- At finite interconversion rates the terminal product ratio differs from the fast-exchange value:
with unit interconversion rates, product-forming rate constants `4` and `2` and strictly positive
initial populations `9` and `1`, the terminal product ratio is exactly `4`, while the fast-exchange
value is `2`. The rapid-exchange reading is a genuine limit and not an identity. -/
theorem finiteExchange_ne_fastExchange :
    terminalRatio 1 1 4 2 9 1 = 4 ∧
      terminalRatio 1 1 4 2 9 1 ≠ 4 / 2 / (1 / 1) := by
  norm_num [terminalRatio]

open Chemlib.Kinetics.ActivatedRateClass Chemlib.Foundations.Premises

/-- Irreversible exit from a conformer through one transition state. -/
structure ConformerExit where
  /-- Common frequency scale for this channel. -/
  A : ℝ
  /-- Transition-state free energy. -/
  Gts : ℝ
  /-- Conformer free energy. -/
  Gstate : ℝ
  A_pos : 0 < A

/-- A normalized example of this process. -/
theorem ConformerExit.nonempty : Nonempty ConformerExit :=
  ⟨⟨1, 1, 0, one_pos⟩⟩

instance : ActivatedRateLaw ConformerExit where
  prefactor := ConformerExit.A
  barrier m := m.Gts - m.Gstate
  prefactor_pos := ConformerExit.A_pos
  rate m := rateConstant m.A m.Gts m.Gstate
  rate_eq _ _ _ := by rw [rateConstant, neg_div]

/-- Weighting each exit rate by its population cancels conformer energies at equal prefactors. -/
theorem ConformerExit.productRatio (a b : ConformerExit) (gas : GasConstant)
    (t : PositiveTemperature) {Z : ℝ} (hZ : 0 < Z) (h : a.A = b.A) :
    molarRate a gas t * population a.Gstate (gas.R * t.T) Z /
      (molarRate b gas t * population b.Gstate (gas.R * t.T) Z) =
        productRatioFromTS a.Gts b.Gts (gas.R * t.T) := by
  change productRate a.A a.Gts a.Gstate _ Z / productRate b.A b.Gts b.Gstate _ Z = _
  rw [← h]
  exact productRatio_eq_ts_only a.A_pos (mul_pos gas.R_pos t.T_pos) hZ

/-- Heating favors the exit with the larger local barrier before population weighting. -/
theorem ConformerExit.selectivity_strictMonoOn (a b : ConformerExit)
    (h : b.Gts - b.Gstate < a.Gts - a.Gstate) :
    StrictMonoOn (selectivityRatio a b) (Set.Ioi 0) :=
  selectivityRatio_strictMonoOn_of_barrier_lt a b h

end

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems

/-- Conformer exit barrier in units of molar thermal energy. -/
noncomputable def reducedBarrier
    (barrier RT : Quantity MolarEnergy) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (barrier / RT)

/-- SI coordinate of the predicted quantity. -/
@[chemlib_simp] theorem reducedBarrier_value
    (barrier RT : Quantity MolarEnergy) :
    (reducedBarrier barrier RT).value =
      barrier.value / RT.value := by
  unfold reducedBarrier
  chemlib_units

/-- The same relation holds in any coherent system of units. -/
@[chemlib_simp] theorem reducedBarrier_toUnits (u : UnitScale)
    (barrier RT : Quantity MolarEnergy) :
    toUnits u (reducedBarrier barrier RT) =
      toUnits u barrier / toUnits u RT := by
  simp only [reducedBarrier, toUnits_cast, toUnits_div]

open Chemlib.Kinetics.ActivatedRateClass

/-- The conformer exit rate depends on the typed reduced activation barrier. -/
theorem exit_rate_reduced (m : ConformerExit) (RT : Quantity MolarEnergy)
    (h : 0 < RT.value) :
    ActivatedRateLaw.rate m RT.value =
      m.A * Real.exp (-(reducedBarrier ⟨m.Gts - m.Gstate⟩ RT).value) := by
  rw [ActivatedRateLaw.rate_eq m h, reducedBarrier_value, neg_div]
  rfl

open ActivatedRateLaw

/-- With matching prefactors the activated selectivity is the transition-state ratio. -/
theorem matched_selectivity {α β : Type*} [ActivatedRateLaw α] [ActivatedRateLaw β]
    (a : α) (b : β) {rt : ℝ} (ht : 0 < rt) (hp : prefactor a = prefactor b) :
    selectivityRatio a b rt = productRatioFromTS (barrier a) (barrier b) rt := by
  rw [selectivityRatio_eq_exp a b ht, hp, div_self (prefactor_pos b).ne', one_mul,
    productRatioFromTS, neg_div]

end Chemlib.OrganicAndInorganic.CurtinHammettPrinciple
