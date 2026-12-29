module

public import Chemlib.Kinetics.DeficiencyZeroTheorem
public import Chemlib.Kinetics.ChemicalMasterEquation
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecificLimits.Basic
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems

/-! # Large-volume limit of stationary product Poisson weights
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

set_option linter.style.longFileDefValue 800

@[expose] public section

namespace Chemlib.Kinetics.ReactionNetwork

noncomputable section

open Chemlib.Dynamics Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Filter Topology Real Stirling

variable {S : Type*} [Fintype S] {b x : S → ℝ}

/-- Counts obtained by rounding each extensive concentration down. -/
def scaledCounts (V : ℝ) (x : S → ℝ) (i : S) := ⌊V * x i⌋₊

/-- Macroscopic cost per volume of observing a concentration vector. -/
def poissonRate (b x : S → ℝ) : ℝ :=
  ∑ i, (x i * log (x i / b i) - x i + b i)

/-- Exact equality of the stochastic rate function and deterministic energy. -/
theorem poissonRate_eq_energy (b x : S → ℝ) :
    poissonRate b x = hornJacksonEnergy b x := by
  simp [poissonRate, hornJacksonEnergy, mul_sub]

/-- The concentration cost is nonnegative. -/
theorem poissonRate_nonneg (hb : IsPos b) (hx : IsPos x) : 0 ≤ poissonRate b x := by
  rw [poissonRate_eq_energy]
  exact hornJacksonEnergy_nonneg hb fun i => (hx i).le

/-- The unique zero of the rate is the reference concentration. -/
theorem poissonRate_zero_iff (hb : IsPos b) (hx : IsPos x) :
    poissonRate b x = 0 ↔ x = b := by
  rw [poissonRate_eq_energy, energy_zero_iff hb hx]

private theorem scalar_identity {V c : ℝ} (hv : 0 < V) (hc : 0 < c)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    -log ((V * c) ^ n / (Nat.factorial n : ℝ) * exp (-(V * c))) / V =
      ((n : ℝ) / V * log ((n / V) / c) - n / V + c) +
        log (stirlingSeq n) / V + log (2 * n) / (2 * n) * (n / V) := by
  have hf : 0 < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hp := pow_pos (mul_pos hv hc) n
  rw [log_mul (div_pos hp hf).ne' (exp_pos _).ne', log_exp, log_div hp.ne' hf.ne',
    log_pow, log_mul hv.ne' hc.ne', log_stirlingSeq_formula,
    log_div hn.ne' (exp_pos _).ne', log_exp, log_div (div_pos hn hv).ne' hc.ne',
    log_div hn.ne' hv.ne']
  field_simp
  ring

/-- Stirling's positive limit controls the bounded log remainder. The square-root
prefactor contributes a second term of order log(count) divided by volume. -/
theorem poisson_scalar_limit {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun V : ℝ =>
      -log ((V * c) ^ ⌊V * a⌋₊ / (Nat.factorial ⌊V * a⌋₊ : ℝ) * exp (-(V * c))) / V)
      atTop (𝓝 (a * log (a / c) - a + c)) := by
  let n := fun V : ℝ => ⌊V * a⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_mul_const ha)
  have hr : Tendsto (fun V => (n V : ℝ) / V) atTop (𝓝 a) := by
    simpa only [n, mul_comm a] using tendsto_nat_floor_mul_div_atTop ha.le
  have main := ((hr.mul ((hr.div_const c).log (div_pos ha hc).ne')).sub hr).add_const c
  have hs := (tendsto_stirlingSeq_sqrt_pi.comp hn).log
    (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have rem : Tendsto (fun V => log (stirlingSeq (n V)) / V) atTop (𝓝 0) :=
    hs.div_atTop tendsto_id
  have h₂ : Tendsto (fun V => 2 * (n V : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num)
  have hl : Tendsto (fun V => log (2 * (n V : ℝ)) / (2 * n V)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h₂
  have h := (main.add rem).add (hl.mul hr)
  rw [add_zero, zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hn.eventually (eventually_gt_atTop 0)]
    with V hv hpos
  exact (scalar_identity hv hc (n := n V) (by exact_mod_cast hpos)).symm

/-- Local large-deviation limit for real volume tending to infinity, with no
integrality constraint on the scaled macroscopic concentration. -/
theorem poisson_large_deviation (hb : IsPos b) (hx : IsPos x) :
    Tendsto (fun V => -log (poissonWeight V b (scaledCounts V x)) / V)
      atTop (𝓝 (poissonRate b x)) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ => poisson_scalar_limit (hb i) (hx i)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
  unfold poissonWeight scaledCounts
  rw [log_prod, ← Finset.sum_neg_distrib, Finset.sum_div]
  intro i _
  have := hb i
  have := Nat.factorial_pos ⌊V * x i⌋₊
  positivity

/-- Complex balance supplies both the exact stationary equation and the limiting
deterministic Lyapunov function for the very same family of weights. -/
theorem stationary_energy_bridge {C R : Type*} [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
    {k : Rates R} (hb : N.IsComplexBalanced k b) (hx : IsPos x) :
    (∀ V > 0, ∀ n, N.master k V (poissonWeight V b) n = 0) ∧
      Tendsto (fun V => -log (poissonWeight V b (scaledCounts V x)) / V)
        atTop (𝓝 (hornJacksonEnergy b x)) := by
  rw [← poissonRate_eq_energy]
  exact ⟨fun _ hv => N.poisson_stationary hv hb, poisson_large_deviation hb.1 hx⟩

/-- Volume times concentration is an amount of substance. -/
def scaledAmount (V : Quantity Volume) (c : Quantity Concentration) : Quantity (base .amount) :=
  Quantity.cast (by dim_eq) (V * c)

/-- The amount transforms with the amount scale. -/
theorem scaledAmount_units (u : UnitScale) (V : Quantity Volume) (c : Quantity Concentration) :
    toUnits u (scaledAmount V c) = toUnits u V * toUnits u c := by
  rw [scaledAmount, toUnits_cast, toUnits_mul]

/-- Avogadro's constant converts the amount into a dimensionless particle number. -/
def particleNumber (V : Quantity Volume) (c : Quantity Concentration) :
    Quantity Dimensionless :=
  Quantity.cast (by dim_eq) (avogadroConstant * scaledAmount V c)

/-- Numerical particle counts do not depend on the units used to read the inputs. -/
theorem particleNumber_units (u : UnitScale) (V : Quantity Volume) (c : Quantity Concentration) :
    toUnits u avogadroConstant * (toUnits u V * toUnits u c) = (particleNumber V c).value := by
  rw [← scaledAmount_units, ← toUnits_mul]
  have h : ReciprocalAmount + base .amount = Dimensionless := by dim_eq
  rw [← toUnits_cast u h]
  change (particleNumber V c).value / dimScale u 0 = _
  rw [dimScale_zero, div_one]


end

noncomputable section


open Chemlib.Kinetics.ReactionNetworkSystem

variable {M S : Type*} [Fintype S] [DecidableEq S] [ReactionNetworkSystem M S] (m : M)

/-- For arbitrary finite channel labels, deviations from a complex-balanced reference
have strictly positive volume cost. -/
theorem poissonRate_pos_of_balance {b x : S → ℝ}
    (hb : ReactionNetworkSystem.IsComplexBalanced m b) (hx : IsPos x) (hne : x ≠ b) :
    0 < poissonRate b x :=
  energy_pos_of_complexBalanced m hb hx hne

end

end Chemlib.Kinetics.ReactionNetwork

set_option linter.hashCommand false in
#lint only docBlame
