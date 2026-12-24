# chemlib

**A strictly audited, machine-checked core library of chemistry in Lean 4.**

`chemlib` is the stable, downward-closed foundation of the FormalChem project: a curated
collection of definitions and theorems spanning theoretical, physical, computational, and
mathematical chemistry. Every declaration is kernel-checked by Lean, free of `sorry` and
non-standard axioms, and covered by independent dual-blind semantic review. It is built on
`mathlib` and depends on nothing below it, playing the role of `mathlib4`, `batteries`, and
`physlib` in the Lean ecosystem: a foundation downstream projects can import and trust.

[API documentation](https://formalchem.github.io/chemlib/) · [Blueprint & dependency graph](blueprint/README.md) · [Live Blueprint](https://formalchem.github.io/chemlib/blueprint/) · [FormalChem portal](https://formalchem.github.io/) · [Changelog](CHANGELOG.md) · [中文](README.zh-CN.md) · Apache-2.0 · Lean 4.36.0

## Installation and quick start

Add `chemlib` to your `lakefile.toml`:

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.27.1"
```

Fetch the prebuilt `mathlib` oleans with `lake exe cache get`. Prebuilt `chemlib` artifacts
can be installed with `lake exe chemlib-cache get`; [`scripts/get_cache.py`](scripts/get_cache.py)
provides offline verification and installation from a local archive.

```lean
import Chemlib.Thermodynamics.EquationOfStateInterface
import Chemlib.SurfaceAndCatalysis.IsothermInterface
import Chemlib.Foundations.Premises
import Chemlib.Foundations.Units

open Chemlib.Foundations.Units
open Chemlib.Foundations.Premises
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.SurfaceAndCatalysis.IsothermClass

-- Dimensioned SI constants carry machine-checked positivity.
example : 0 < gasConstant.value := gasConstant_pos

-- Every equation of state inherits the generic compressibility laws.
example {α : Type*} [EquationOfState α] (m : α) (t : PositiveTemperature)
    (v : PositiveVolume) (hv : EquationOfState.minVolume m < v.V)
    (hp : 0 < EquationOfState.pressure m t.T v.V) :
    0 < compressibilityFactor m t.T v.V :=
  compressibilityFactor_pos_of_positivePressure m t v hv hp

-- Every adsorption isotherm inherits the generic coverage bounds.
example {α : Type*} [AdsorptionIsotherm α] (m : α) (q : PositivePressure) :
    AdsorptionIsotherm.coverage m q.P ∈ Set.Icc (0 : ℝ) 1 :=
  coverage_mem_Icc_of_positivePressure m q
```

## Library overview

| Metric | Value |
|---|---:|
| Lean 4 modules | **377** under `Chemlib/` (**355** non-barrel + **22** domain `All.lean` barrels) plus the root `Chemlib.lean`, giving **378** compiled modules |
| Catalog entries | **343** proved (**6,736** registered theorems; **5** retired entries) |
| Audited declarations | **6,748** (6,736 catalog theorems + 12 shared `Foundations.Premises` declarations) |
| Semantic audit verdicts | **262** `verified_faithful` (76.4%), **81** `verified_with_caveats` (23.6%), **0** `stale` |
| Witnessed premise structures | **138** |
| `sorry`, non-standard axioms, files over 800 lines | **0**, **0**, **0** |
| Bare `import Mathlib.Tactic` lines, domain bare-constant modules without `Premises` | **0**, **0** |

- **Core interfaces.** `EquationOfState`, `CanonicalEnsemble`, `ActivatedRateLaw`,
  `AdsorptionIsotherm`, `StoichiometricSystem`, `LinearTransportLaw` (with `LinearFluxLaw`), and
  `ReversibleInterface` each fix the minimal carrier data of a model family, prove generic
  theorems once, and instantiate named carriers that inherit them. The seven interface groups
  span **89** modules and supply **155** generic theorems, with **9–15** domain consumer modules
  each.
- **Shared premises.** [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  records physical state assumptions (positive temperature, pressure, volume, amount,
  concentration, and activity; fluid and solution states) and appears in the public signatures
  of **157** modules.
- **Dimensioned quantities.** `Chemlib.Foundations.Units` defines `Quantity d` indexed by
  rational SI dimensions, exact defining constants, and unit scales; `dim_eq` discharges
  dimension identities in **76** modules, and **115** modules declare **266** `chemlib_simp`
  rules. **81** domain modules across **16** domains use `Quantity` (**90** modules in total).
- **Domains.** All **22** domain directories expose an `All` barrel; `import Chemlib`
  re-exports all 22 barrels together with `Chemlib.Foundations.DimensionalLaws`. Proof
  automation includes `dim_eq`, `chemlib_simp`, `positivity` and `fun_prop` extensions,
  `chemlib_auto`, and the `Chemlib.Meta.ChemTactics` tactics `chemlib_pos`, `chemlib_units`,
  and `chemlib_simp_all`.

## Documentation and verification

- **Online API documentation**: [https://formalchem.github.io/chemlib/](https://formalchem.github.io/chemlib/).
- [`docs/API_MAP.md`](docs/API_MAP.md) ([中文](docs/zh-CN/API_MAP.md)) — import surfaces, core
  typeclasses, SI units, tactics, domain directory, and tutorials.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)
  ([中文](docs/zh-CN/ASSUMPTION_LEDGER.md)) — every premise structure with its non-vacuity witness.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md)
  ([中文](docs/zh-CN/SEMANTIC_AUDIT.md)) — the dual-blind audit ledger with verdicts, caveats,
  and watched files.
- [`Examples/`](Examples/) — 14 compiled end-to-end tutorials; [`ChemlibTest/`](ChemlibTest/) — regression checks for public APIs; [Blueprint portal](https://formalchem.github.io/chemlib/blueprint/); [`CHANGELOG.md`](CHANGELOG.md) — release history.

Verify a checkout locally:

```bash
lake build                         # compile the library with warnings as errors
lake lint                          # batteries/runLinter via Chemlib.LintAll
lake exe module-system             # verify all 378 compiled modules carry Lean 4.36 module data
python3 -B scripts/check_repo.py   # catalog, audit anchors, source policy, axioms, hygiene
```

`check_repo.py` runs standalone against the local Git history. Additional checks:
`python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
`python3 -B scripts/build_blueprint.py --check`, `python3 -B scripts/architecture_metrics.py --check-v023`,
`python3 -B scripts/self_test_ci.py`, and `bash scripts/check_examples.sh`.

## Ecosystem, contributing, and citation

| Repository | Role |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | Strictly audited, `mathlib`-grade core library (this repository) |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | Open research and incubation platform built on `chemlib` |
| [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | Research artifacts and experiments |

Contribution rules, promotion criteria, and review requirements are in
[`CONTRIBUTING.md`](CONTRIBUTING.md), [`GOVERNANCE.md`](GOVERNANCE.md), and
[`DECISION_MAKING.md`](DECISION_MAKING.md).

If you use `chemlib` in your research, cite it with [`CITATION.cff`](CITATION.cff):

```bibtex
@software{chemlib,
  title = {chemlib: A Strictly Audited, Machine-Checked Core Library of Chemistry in Lean 4},
  author = {Hu, Keqin and {FormalChem Contributors}},
  version = {0.27.1},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
