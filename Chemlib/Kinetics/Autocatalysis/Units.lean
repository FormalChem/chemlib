module
public import Chemlib.Kinetics.ReactionNetworkClass

public import Chemlib.Kinetics.Autocatalysis
public import Chemlib.Foundations.QuantityBridge

/-!
# Concentration and growth in a closed autocatalytic reactor

The exact logistic solution has a constant doubling interval for the product/substrate
ratio. The product concentration itself saturates and does not double indefinitely.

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

namespace Chemlib.Kinetics
namespace Autocatalysis

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.QuantityBridge

variable (M : AutocatalysisModel) (τ t : Quantity (base .time))

/-- Product concentration along the closed-reactor solution, with SI model parameters. -/
def productConcentration : Quantity Concentration := ⟨product M τ.value t.value⟩

/-- Substrate remaining in the closed batch. -/
def substrate : Quantity Concentration :=
  (⟨M.total⟩ : Quantity Concentration) - productConcentration M τ t

/-- The dimensional material balance. -/
@[chemlib_stoich_simp] theorem batch_total :
    substrate M τ t + productConcentration M τ t = (⟨M.total⟩ : Quantity Concentration) := by
  unfold substrate
  apply Quantity.ext
  chemlib_stoich

/-- Fraction converted, independent of concentration units. -/
theorem conversion_in_units (u : UnitScale) :
    toUnits u (productConcentration M τ t) / toUnits u (⟨M.total⟩ : Quantity Concentration) =
      product M τ.value t.value / M.total :=
  dimensionless_ratio_unit_invariant u _ _

/-- Bimolecular rate coefficient in coherent SI units. -/
def coefficient : Quantity (Frequency - Concentration) := ⟨M.rate⟩

/-- Instantaneous product formation rate. -/
def production : Quantity ReactionRate :=
  Quantity.cast (by dim_eq) (coefficient M * productConcentration M τ t * substrate M τ t)

/-- The rate agrees with the derivative of the closed-reactor solution. -/
theorem production_derivative :
    HasDerivAt (product M τ.value) (production M τ t).value t.value :=
  product_hasDerivAt M τ.value t.value

/-- A finite reaction time gives strictly positive formation. -/
theorem production_pos : 0 < (production M τ t).value := by
  obtain ⟨hp, hs⟩ := product_bounds M τ.value t.value
  exact mul_pos (mul_pos M.rate_pos hp) (sub_pos.mpr hs)

/-- The rate law commutes with coherent changes of units. -/
@[chemlib_simp] theorem toUnits_production (u : UnitScale) :
    toUnits u (production M τ t) = toUnits u (coefficient M) *
      toUnits u (productConcentration M τ t) * toUnits u (substrate M τ t) := by
  unfold production
  chemlib_units

/-- Growth frequency for the product/substrate ratio. -/
def growthFrequency : Quantity Frequency :=
  Quantity.cast (by dim_eq) (coefficient M * (⟨M.total⟩ : Quantity Concentration))

/-- Doubling time of the ratio, or of the linearized early growth law. -/
def doublingTime : Quantity (base .time) :=
  Quantity.cast (by dim_eq) ((⟨Real.log 2⟩ : Quantity Dimensionless) / growthFrequency M)

/-- The doubling time is strictly positive. -/
theorem doublingTime_pos : 0 < (doublingTime M).value :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos M.rate_pos M.total_pos)

/-- Coherent time units give the same dimensionless growth exponent. -/
@[chemlib_simp] theorem toUnits_doublingTime (u : UnitScale) :
    toUnits u (doublingTime M) = Real.log 2 / toUnits u (growthFrequency M) := by
  rw [doublingTime, toUnits_cast, toUnits_div, toUnits_dimensionless]

/-- The ratio grows exponentially even when the product is close to saturation. -/
theorem concentration_ratio :
    (sameDimRatio (productConcentration M τ t) (substrate M τ t)).value =
      Real.exp (M.rate * M.total * (t.value - τ.value)) := by
  change product M τ.value t.value / (M.total - product M τ.value t.value) = _
  rw [div_eq_iff (sub_pos.mpr (product_bounds M τ.value t.value).2).ne']
  unfold product
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- Advancing by one doubling interval doubles the exact concentration ratio. -/
theorem ratio_doubles :
    (sameDimRatio (productConcentration M τ (t + doublingTime M))
      (substrate M τ (t + doublingTime M))).value =
      2 * (sameDimRatio (productConcentration M τ t) (substrate M τ t)).value := by
  rw [concentration_ratio, concentration_ratio]
  have h : M.rate * M.total ≠ 0 := (mul_pos M.rate_pos M.total_pos).ne'
  have he : M.rate * M.total * ((t + doublingTime M).value - τ.value) =
      Real.log 2 + M.rate * M.total * (t.value - τ.value) := by
    change M.rate * M.total * (t.value + Real.log 2 / (M.rate * M.total) - τ.value) = _
    rw [mul_sub, mul_add, mul_div_cancel₀ _ h]
    ring
  rw [he, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]


noncomputable section


open Chemlib.Foundations

open Chemlib.Foundations.Units

/-- A + B → 2B consumes one substrate molecule per new autocatalyst molecule. -/
instance batchStoichiometry : StoichiometricSystem AutocatalysisModel (Fin 2) Unit where
  ν _ := Matrix.of fun i _ => ![-1, 1] i
  change _ v := ![-v (), v ()]
  balance _ v := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Stoichiometry.castReal]

/-- The product derivative fixes the full substrate and product velocity vector. -/
theorem batch_velocity (m : AutocatalysisModel) (τ t : Quantity (base .time)) :
    ![deriv (fun s => m.total - product m τ.value s) t.value, deriv (product m τ.value) t.value] =
      StoichiometricSystem.change m (fun _ : Unit => (production m τ t).value) := by
  have h := production_derivative m τ t
  rw [(h.const_sub m.total).deriv, h.deriv]
  rfl

end

end Autocatalysis

noncomputable section


open ReactionNetworkSystem

/-- Closed batch reaction A + B → 2B. -/
structure AutocatalyticNetwork where
  /-- Autocatalytic reaction parameters. -/
  m : Autocatalysis.AutocatalysisModel

instance AutocatalyticNetwork.system :
    ReactionNetworkSystem AutocatalyticNetwork (Fin 2) where
  ComplexLabel _ := Fin 2
  ReactionLabel _ := Fin 1
  toNetwork _ :=
    { complexVec := ![![1, 1],
        ![0, 2]]
      source := ![0]
      target := ![1] }
  rateConst n := ![n.m.rate]
  rateConst_pos n i := by
    fin_cases i
    · exact n.m.rate_pos

/-- The closed-system flux conserves the sum of the two concentrations. -/
theorem AutocatalyticNetwork.flux (n : AutocatalyticNetwork) (x : Fin 2 → ℝ) :
    netFlux n x = ![-n.m.rate * x 0 * x 1, n.m.rate * x 1 * x 0] := by
  rw [netFlux_eq_sum]
  funext i
  fin_cases i <;>
    simp [massActionFlux, ReactionLabel, toNetwork, rateConst,
      Fin.prod_univ_succ, ReactionNetwork.rxnVec] <;> ring

open Autocatalysis in
/-- The logistic product trajectory has exactly the network production rate. -/
theorem AutocatalyticNetwork.solution (n : AutocatalyticNetwork) (τ t : ℝ) :
    HasDerivAt (product n.m τ)
      (netFlux n ![n.m.total - product n.m τ t, product n.m τ t] 1) t := by
  rw [n.flux]
  exact product_hasDerivAt n.m τ t


end

end Chemlib.Kinetics

end
