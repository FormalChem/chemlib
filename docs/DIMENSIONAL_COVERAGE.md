# Dimensional Coverage and Unit Interoperability

This page documents the seven-dimensional SI/ISQ dimensional algebra in
`Chemlib.Foundations.Units` and its companion modules, the semantic coverage ledger for
dimensionally typed statements across the catalog, and the standalone
`chemlib-physlib-bridge` interoperability package.

## 1. Seven-dimensional SI/ISQ dimensional algebra

### 1.1 Base dimensions and quantities

`Chemlib.Foundations.Units` indexes every physical magnitude by a rational exponent
vector over the seven SI base dimensions:

```lean
inductive BaseDimension
  | length | mass | time | current | temperature | amount | luminousIntensity
  deriving DecidableEq, Fintype

abbrev Dimension := BaseDimension → ℚ

theorem card_baseDimension : Fintype.card BaseDimension = 7 := by rfl

@[ext] structure Quantity (d : Dimension) where
  value : ℝ
```

`BaseDimension` carries `DecidableEq` and `Fintype` instances, so dimension equalities
are decidable and finite sums over the seven bases are available for scale products.
`Quantity d` pairs a real magnitude with its dimension index; `Quantity.cast` transports
a quantity along an equality of dimensions without changing its magnitude, and
`Quantity.value_injective` states that the magnitude determines the quantity at each
fixed dimension. At each fixed dimension `Quantity d` carries `AddCommGroup`,
`Module ℝ`, and `LinearOrder` instances, together with `NormedAddCommGroup` and
`NormedSpace ℝ` instances induced through `valueLinearEquiv`; the modules preserve
`MeasureTheory` and `Fourier` guards. Products add exponents (`HMul` into
`Quantity (d + e)`), quotients subtract them (`HDiv` into `Quantity (d - e)`), and
addition requires matching dimensions.

The named dimension abbreviations (each tagged `@[chemlib_dim]`) include `Volume`,
`Dimensionless`, `Pressure`, `Frequency`, `InversePressure`, `AdsorptionRateConst`,
`MolarVolume`, `Concentration`, `ReactionRate`, `ElectricPotential`, `MolarEnergy`,
`Charge`, `Energy`, `Entropy`, `MolarEntropy`, `Action`, `MolarCharge`,
`ReciprocalAmount`, `Force`, `Area`, `Velocity`, `Power`, `MolarMass`, and `Density`.
Exact 2019 SI constants are provided as quantities: `avogadroConstant`,
`boltzmannConstant`, `elementaryCharge`, `planckConstant`, `gasConstant`, and
`faradayConstant`, each with a positivity theorem.

### 1.2 `qpow` versus dimensionless `rpow`

`Quantity.qpow` raises a dimensioned quantity to a rational power and scales its
dimension by that exponent:

```lean
def qpow (x : Quantity d) (q : ℚ) : Quantity (q • d) := ⟨x.value ^ (q : ℝ)⟩
```

`Quantity.rpow` is restricted to dimensionless quantities so that the dimension index
remains rational:

```lean
def rpow (x : Quantity Dimensionless) (r : ℝ) : Quantity Dimensionless := ⟨x.value ^ r⟩
```

Both families carry value lemmas (`qpow_value`, `rpow_value`), unit laws (`qpow_zero`,
`qpow_one`, `rpow_zero`, `rpow_one`), guarded algebraic laws (`qpow_add`, `rpow_add`,
`qpow_pos`, `rpow_pos` require `0 < x.value`; `qpow_mul`, `qpow_neg`, `rpow_mul` require
`0 ≤ x.value`), and the dimension cast `qpow_dimensionless_cast : q • Dimensionless = Dimensionless`.

These operations are totalized through Lean's `Inv`, `zpow`, and `Real.rpow`:
`0⁻¹ = 0`, `0^(−n) = 0`, `0^0 = 1`, and negative bases follow `Real.rpow`'s
complex-branch convention `exp(y log|x|) cos(π y)`. Every algebraic law is guarded
(`0 < x.value` for `qpow_add`, `rpow_add`, `qpow_pos`, `rpow_pos` and the log laws;
`0 ≤ x.value` for `qpow_mul`, `qpow_neg`, `rpow_mul`; `x.value ≠ 0` for
`mul_inv_cancel`, `inv_mul_cancel`, `zpow_add`), so physical readings require positive
bases. `Quantity.exp` and `Quantity.log` act on `Quantity Dimensionless`; `Quantity.log`
uses `Real.log` (totalized as `log 0 = 0` and `log x = log|x|` for `x < 0`), and
`log_mul`, `log_div`, `log_qpow`, `log_rpow`, and `exp_log` carry `0 < x.value`
hypotheses.

### 1.3 `HasQuantityDerivAt`

`Chemlib.Foundations.UnitSystems` defines a dimension-aware derivative whose codomain
carries the output-minus-input dimension:

```lean
def HasQuantityDerivAt {dx df : Dimension} (f : Quantity dx → Quantity df)
    (f' : Quantity (df - dx)) (x : Quantity dx) : Prop :=
  HasDerivAt (fun t : ℝ => (f ⟨t⟩).value) f'.value x.value
```

The module proves the calculus rules `hasQuantityDerivAt_const`,
`hasQuantityDerivAt_add`, `hasQuantityDerivAt_smul`, `hasQuantityDerivAt_mul`,
`hasQuantityDerivAt_exp`, `hasQuantityDerivAt_log`, `hasQuantityDerivAt_comp`, and the
unit-scale covariance theorem `hasQuantityDerivAt_scale_covariant`, which transports a
quantity derivative to a derivative of the `toUnits`/`ofUnits` reading under any positive
`UnitScale`. The same module supplies `reactionQuotient` with `reactionQuotient_value`,
`reactionQuotient_pos` (requiring `∀ i, 0 < (a i).value`), and
`reactionQuotient_unit_invariant`.

### 1.4 `Premises.toQuantity` projections

`Chemlib.Foundations.QuantityBridge` defines the ten base premise-to-quantity
projections under the `Chemlib.Foundations.Premises.*` root namespace, preserving the
acyclic import graph of `Chemlib.Foundations.Premises`. Each projection has a matching
positivity theorem:

| Premise | Projection type | Positivity theorem |
| --- | --- | --- |
| `PositiveTemperature` | `Quantity (base .temperature)` | `PositiveTemperature.toQuantity_pos` |
| `GasConstant` | `Quantity MolarEntropy` | `GasConstant.toQuantity_pos` |
| `BoltzmannConstant` | `Quantity Entropy` | `BoltzmannConstant.toQuantity_pos` |
| `FaradayConstant` | `Quantity MolarCharge` | `FaradayConstant.toQuantity_pos` |
| `PlanckConstant` | `Quantity Action` | `PlanckConstant.toQuantity_pos` |
| `PositiveVolume` | `Quantity Volume` | `PositiveVolume.toQuantity_pos` |
| `PositivePressure` | `Quantity Pressure` | `PositivePressure.toQuantity_pos` |
| `PositiveAmount` | `Quantity (base .amount)` | `PositiveAmount.toQuantity_pos` |
| `PositiveConcentration` | `Quantity Concentration` | `PositiveConcentration.toQuantity_pos` |
| `PositiveActivity` | `Quantity Dimensionless` | `PositiveActivity.toQuantity_pos` |

The full Lean names are
`Chemlib.Foundations.Premises.<Premise>.toQuantity` and
`Chemlib.Foundations.Premises.<Premise>.toQuantity_pos`. The projections interpret
symbolic positive premise scalars as coherent SI magnitudes; callers supplying non-SI
readings must convert via `Reading.si` or `ofUnits`. `QuantityBridge` also provides
`Reading`, `sameDimRatio`, `sameDimRatio_ne_zero`, `posRatio`, `posRatio_value`,
`posRatio_pos`, the dimension identities `pressure_add_molarVolume`,
`molarEnergy_sub_molarVolume`, `pressure_mul_molarVolume_eq_molarEnergy`, and the
dimensionless-reading invariance lemmas `dimScale_exp`, `dimScale_log`, `dimScale_rpow`,
`dimScale_sameDimRatio`, and `dimScale_reactionQuotient`. `UnitScale` models purely
multiplicative coherent base-unit changes and cannot represent affine offsets such as
Celsius zero.

### 1.5 `dim_check` and `unit_convert`

`Chemlib.Meta.UnitConvertTactics` supplies two `macro_rules` tactic wrappers alongside
the `chemlib_convert` and `chemlib_interval` elaborators and the `chemlib_bound` wrapper:

- `dim_check` closes dimension equalities and homogeneous quantity type constraints with
  `solve | dim_eq | chemlib_units`.
- `unit_convert` normalizes coherent-unit conversions, including named chemistry scales,
  with `solve | chemlib_convert | chemlib_units`.

Every proof produced by these tactics is kernel-checked. `chemlib_convert` first tries
the calibrated reading pipeline (`simp`/`norm_num`/`field_simp`/`nlinarith`/`positivity`/`ring1`)
and falls back to `chemlib_units` when `solveReading` fails; `unit_convert`'s outer
`chemlib_units` fallback is therefore redundant with `chemlib_convert`'s own internal
fallback. The calibrated scales use exact SI 2019 constants
(`e = 1602176634/10^28 C`, `c = 299792458 m/s`, `bar = 100000 Pa`, `atm = 101325 Pa`,
thermochemical `kcal = 4184 J/mol`), while `AtomicUnits` is a symbolic structure with
arbitrary positive `bohr` and `hartree`, so `chemlib_convert` cannot certify a.u. <-> SI
conversions against the 2019 SI constants. `wavenumberScale` uses exact `c` times the
symbolic `p.h`.

## 2. Semantic coverage ledger

The coverage ledger classifies all **398** candidate catalog entries:

- **378** entries carry in-file quantity statements (`Quantity`, `dimScale`, or
  `toUnits` tokens in their module);
- **13** entries are pure-math dimensionless exemptions;
- **7** entries are physical-bearing targets closed by companion quantity statements.

The physical-bearing denominator is **385** (378 existing + 7 closures), and all
**7 / 7** physical-bearing targets are closed. Companion quantity closures reference the
underlying scalar declarations rather than duplicating them, and all closures keep every
module within the 800-line gate.

### 2.1 Pure-math dimensionless exemptions (13)

| ID | Domain | Path | Reason |
| --- | --- | --- | --- |
| `M2-Stoichiometry` | Foundations | `Chemlib/Foundations/Stoichiometry.lean` | Pure integer/rational stoichiometric subspace algebra |
| `M2-Farkas` | Foundations | `Chemlib/Foundations/Farkas.lean` | Pure linear-algebraic Farkas alternative lemma (dimensionless ℝ^n cones) |
| `M4-W2-JensenConvexity` | Foundations | `Chemlib/Foundations/JensenConvexity.lean` | Pure convex-analysis Jensen inequality |
| `M4-W9-CourantFischer` | Foundations | `Chemlib/Foundations/CourantFischer.lean` | Pure finite-dimensional Hermitian min-max spectral theorem |
| `M4-W9-MatrixTree` | Foundations | `Chemlib/Foundations/MatrixTree.lean` | Pure algebraic graph-theory Kirchhoff matrix-tree theorem |
| `M4-W9-PerronFrobenius` | Foundations | `Chemlib/Foundations/PerronFrobenius.lean` | Pure nonnegative-matrix Perron-Frobenius spectral theorem |
| `M4-W15-MotzkinTransposition` | Foundations | `Chemlib/Foundations/MotzkinTransposition.lean` | Pure linear-algebraic Motzkin transposition theorem |
| `M5-W23-AdditionTheorem` | QuantumChemistry | `Chemlib/QuantumChemistry/AdditionTheorem.lean` | Pure spherical-harmonic addition theorem on S^2 (dimensionless) |
| `M5-W22-ClebschGordan` | QuantumChemistry | `Chemlib/QuantumChemistry/ClebschGordan.lean` | Pure SU(2) angular-momentum representation coupling coefficients (dimensionless) |
| `CORE-FOUND-08` | Bridges | `Chemlib/Bridges/StoichiometricSystemInterface.lean` | Abstract stoichiometric system bridge interface |
| `CORE-FOUND-10` | Foundations | `Chemlib/Foundations/ReactionBalancing.lean` | Pure algebraic chemical reaction balancing (integer nullspace) |
| `CORE-FOUND-11` | Foundations | `Chemlib/Foundations/StoichiometricSystemClass.lean` | Abstract dimensionless stoichiometric system interface |
| `CORE-STRUCT-07` | Structure | `Chemlib/Structure/MatchingPolynomial.lean` | Pure graph-theoretic matching polynomial & Heilmann-Lieb roots |

### 2.2 Physical-bearing companion closures (7 / 7)

| ID | Path | Closure mode | Target module | Exact Lean FQNs |
| --- | --- | --- | --- | --- |
| `CORE-FOUND-14` | `Chemlib/Foundations/Premises.lean` | `typed_projections_in_QuantityBridge` | `Chemlib/Foundations/QuantityBridge.lean` | `Chemlib.Foundations.Premises.PositiveTemperature.toQuantity`, `Chemlib.Foundations.Premises.GasConstant.toQuantity`, `Chemlib.Foundations.Premises.BoltzmannConstant.toQuantity`, `Chemlib.Foundations.Premises.FaradayConstant.toQuantity`, `Chemlib.Foundations.Premises.PlanckConstant.toQuantity`, `Chemlib.Foundations.Premises.PositiveVolume.toQuantity`, `Chemlib.Foundations.Premises.PositivePressure.toQuantity`, `Chemlib.Foundations.Premises.PositiveAmount.toQuantity`, `Chemlib.Foundations.Premises.PositiveConcentration.toQuantity`, `Chemlib.Foundations.Premises.PositiveActivity.toQuantity` |
| `CORE-FOUND-09` | `Chemlib/Foundations/LinearTransportClass.lean` | `in_file_quantity_laws` | `Chemlib/Foundations/LinearTransportClass.lean` | `Chemlib.Foundations.QuantityLinearTransport.quantityFlux`, `Chemlib.Foundations.QuantityLinearTransport.lawQuantityFlux_value`, `Chemlib.Foundations.QuantityLinearTransport.lawQuantityDissipation_nonneg` |
| `CORE-FOUND-06` | `Chemlib/Bridges/LinearTransportInterface.lean` | `in_file_quantity_laws` | `Chemlib/Bridges/LinearTransportInterface.lean` | `Chemlib.Foundations.LinearTransportQuantity.heterogeneousFlux`, `Chemlib.Foundations.LinearTransportQuantity.totalDissipation`, `Chemlib.Foundations.LinearTransportQuantity.totalDissipation_nonneg`, `Chemlib.Foundations.LinearTransportQuantity.fick_quantity_flux`, `Chemlib.Foundations.LinearTransportQuantity.darcy_quantity_flux`, `Chemlib.Foundations.LinearTransportQuantity.poiseuille_quantity_flux`, `Chemlib.Foundations.LinearTransportQuantity.film_quantity_flux`, `Chemlib.Foundations.LinearTransportQuantity.migration_quantity_flux` |
| `CORE-KIN-06` | `Chemlib/Kinetics/Autocatalysis.lean` | `overlay_companion_referencing_scalar` | `Chemlib/Kinetics/DimensionalKinetics.lean` | `Chemlib.Kinetics.DimensionalKinetics.autocatalysis_quantity_closure` |
| `M5-W25-ThermalDesorption` | `Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean` | `overlay_companion_referencing_scalar` | `Chemlib/Kinetics/DimensionalKinetics.lean` | `Chemlib.Kinetics.DimensionalKinetics.thermalDesorptionRateQ`, `Chemlib.Kinetics.DimensionalKinetics.thermalDesorption_quantity_closure`, `Chemlib.Kinetics.DimensionalKinetics.thermalDesorption_quantity_derivative` |
| `M4-W17-SommerfeldGas` | `Chemlib/MaterialsAndSolidState/SommerfeldGas.lean` | `overlay_companion_referencing_scalar` | `Chemlib/Bridges/DimensionalLaws.lean` | `Chemlib.Bridges.DimensionalLawsV36.sommerfeldPressureQ`, `Chemlib.Bridges.DimensionalLawsV36.sommerfeldGas_quantity_closure`, `Chemlib.Bridges.DimensionalLawsV36.sommerfeldGas_coldPressure_quantity` |
| `M5-W26-MeanFieldMagnetization` | `Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean` | `overlay_companion_referencing_scalar` | `Chemlib/Bridges/DimensionalLaws.lean` | `Chemlib.Bridges.DimensionalLawsV36.meanField_quantity_closure`, `Chemlib.Bridges.DimensionalLawsV36.meanField_quantity_paramagnetic` |

The companion closures record the totalized/logarithmic and modelling caveats carried
by the corresponding catalog entries (`CORE-FOUND-02`, `CORE-FOUND-06`, `CORE-FOUND-07`,
`CORE-FOUND-09`, `CORE-KIN-03`).

### 2.3 Flagship chemical laws (7)

Each flagship law is stated on typed `Quantity` values and linked to its scalar
counterpart by a `..._value` or `..._bridge` theorem and a real derivative theorem:

| Law | Module | Exact Lean FQNs |
| --- | --- | --- |
| `chemical_potential` | `Chemlib/Bridges/DimensionalLaws.lean` | `Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ`, `Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ_bridge`, `Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ_one`, `Chemlib.Bridges.DimensionalLawsV36.chemicalPotentialQ_mono_activity` |
| `van_t_hoff_equilibrium` | `Chemlib/Bridges/DimensionalLaws.lean` | `Chemlib.Bridges.DimensionalLawsV36.equilibriumFreeEnergyQ`, `Chemlib.Bridges.DimensionalLawsV36.equilibriumFreeEnergyQ_equilibriumConstant`, `Chemlib.Bridges.DimensionalLawsV36.vantHoffSlopeQuantity_gasConstant`, `Chemlib.Bridges.DimensionalLawsV36.vantHoff_log_derivative` |
| `gibbs_helmholtz` | `Chemlib/Bridges/DimensionalLaws.lean` | `Chemlib.Bridges.DimensionalLawsV36.gibbsHelmholtz_quantity_derivative` |
| `nernst_potential` | `Chemlib/Electrochemistry/DimensionalElectrochemistry.lean` | `Chemlib.Electrochemistry.DimensionalElectrochemistry.nernstPotentialQuantity`, `Chemlib.Electrochemistry.DimensionalElectrochemistry.nernstPotentialQuantity_bridge`, `Chemlib.Electrochemistry.DimensionalElectrochemistry.nernst_log_derivative` |
| `arrhenius_eyring` | `Chemlib/Kinetics/DimensionalKinetics.lean` | `Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity`, `Chemlib.Kinetics.DimensionalKinetics.arrheniusQuantity_exp_deriv`, `Chemlib.Kinetics.DimensionalKinetics.eyringQuantity`, `Chemlib.Kinetics.DimensionalKinetics.eyringQuantity_bridge` |
| `fick_first_law` | `Chemlib/ChemicalEngineering/DimensionalTransport.lean` | `Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient`, `Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient_hasQuantityDerivAt`, `Chemlib.ChemicalEngineering.DimensionalTransport.fickFluxGradient_profile` |
| `michaelis_menten` | `Chemlib/Foundations/DimensionalChemistry.lean` | `Chemlib.Foundations.DimensionalChemistry.michaelisMentenQuantity`, `Chemlib.Foundations.DimensionalChemistry.michaelisMenten_hasQuantityDerivAt`, `Chemlib.Foundations.DimensionalChemistry.michaelisMenten_initialRate_slope` |

## 3. `chemlib-physlib-bridge` interoperability architecture

`chemlib-physlib-bridge` is a standalone Lean package (`name = "chemlib_physlib_bridge"`,
Apache-2.0) that provides kernel-checked interoperability between Chemlib's seven
rational SI dimensions and Physlib's ISQ units. It is independent of the `chemlib`
library build: it pins Lean `v4.37.1`, Mathlib `v4.37.1`
(`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`), Physlib
(`cd4d4e0bf5056da7e13cb1b739535c4a08d4cb39`), and a local read-only path dependency on a
`chemlib` checkout. The package enables artifact cache restoration for Mathlib and
Physlib and exposes the root module `ChemlibPhyslibBridge`, which imports three
components:

- **`ChemlibPhyslibBridge.DimensionIso`** — defines the explicit correspondence
  `baseDimensionEquiv : BaseDimension ≃ ISQDimensionBase` on the seven base dimensions
  and lifts it to `dimensionEquiv : Dimension ≃ Physlib.Dimension`. The equivalence
  preserves the dimension algebra: `dimensionEquiv_zero` (zero maps to the
  multiplicative identity), `dimensionEquiv_add` (exponent addition maps to dimension
  multiplication), `dimensionEquiv_neg` (negation maps to inversion),
  `dimensionEquiv_smul` (rational scaling maps to rational dimension powers), and
  `dimensionEquiv_exponent` (each Physlib ISQ exponent equals the corresponding Chemlib
  exponent).
- **`ChemlibPhyslibBridge.QuantityIso`** — transports values, order, and arithmetic
  between Chemlib's indexed quantities and Physlib's dimension-tagged `WithDim` values:
  `quantityEquiv (d) : Quantity d ≃ WithDim (dimensionEquiv d) ℝ` with
  `quantityEquiv_value`, `quantityEquiv_symm_apply`, `quantityEquiv_apply_symm`,
  `quantityEquiv_le_iff`, `quantityEquiv_lt_iff`, `quantityEquiv_mul`, and
  `quantityEquiv_div`. It also converts seven-slot positive Physlib scales into Chemlib
  `UnitScale`s (`chemlibScaleOfPhyslib`, `chemlibScaleOfSI`) and proves scale-factor
  agreement: `chemlibScaleOfPhyslib_base`, `dimScale_agrees`, and
  `siUnitChoices_dimScale_agrees` show that Chemlib's `dimScale` equals Physlib's
  parametric scale fold for the corresponding dimension.
- **`ChemlibPhyslibBridge.LTMCTSublattice`** — embeds the five-dimensional LTMCT
  sublattice (`length`, `time`, `mass`, `charge`, `temperature`) into the seven-dimensional
  Chemlib system by setting the `amount` and `luminousIntensity` exponents to zero:
  `ChemlibLTMCTDimension := {d : Dimension // d .amount = 0 ∧ d .luminousIntensity = 0}`,
  with `ltmctDimensionMap`, `ltmctDimensionLift`, `ltmctDimensionMap_lift`,
  `ltmctDimensionEquiv`, `ltmctDimensionEmbedding`, `ltmctQuantityEquiv`, and
  `ltmctQuantityToDimensionful`. The module also proves that Physlib's ISQ-to-LTMCT
  projection forgets the `amount` and `luminousIntensity` bases:
  `isqProjection_forgets_amount`, `isqProjection_forgets_luminousIntensity`,
  `isqProjection_not_injective`, `chemlibProjection_forgets_amount`, and
  `chemlibProjection_forgets_luminousIntensity`.

`scripts/VerifyAxioms.lean` in the bridge package prints the axiom dependencies of all
33 public declarations, confirming that the interoperability results rely only on the
standard axioms.
