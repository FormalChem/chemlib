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
rev = "v0.26.0"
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
| Lean modules under `Chemlib/` | **347** (324 non-barrel + 22 domain `All.lean` barrels + `Chemlib.lean`) |
| Catalog entries | **312** proved (**6,107** registered theorems) |
| Audited declarations | **6,119** (6,107 catalog theorems + 12 `Foundations.Premises`) |
| Semantic audit verdicts | **230** `verified_faithful`, **82** `verified_with_caveats`, **0** `stale` |
| Witnessed premise structures | **130** |
| `sorry`, non-standard axioms, files over 800 lines | **0**, **0**, **0** |

- **Core typeclasses.** `EquationOfState`, `CanonicalEnsemble`, `ActivatedRateLaw`, and
  `AdsorptionIsotherm` each fix the minimal carrier data of a model family, prove generic
  theorems once, and instantiate named carriers that inherit them. The four interfaces supply
  **140** generic theorems.
- **Shared premises.** [`Chemlib.Foundations.Premises`](Chemlib/Foundations/Premises.lean)
  records physical state assumptions (positive temperature, pressure, volume, amount,
  concentration, and activity; fluid and solution states) and appears in the public signatures
  of **137** modules.
- **Dimensioned quantities.** `Chemlib.Foundations.Units` defines `Quantity d` indexed by
  rational SI dimensions, exact defining constants, and unit scales; `dim_eq` discharges
  dimension identities. **33** domain modules across **13** domains use `Quantity`.
- **Domains.** **20** chemistry domains plus the `Meta` proof-automation directory each expose
  an `All` barrel; `import Chemlib` re-exports all 22 barrels together with
  `Chemlib.Foundations.DimensionalLaws`. Proof automation includes `dim_eq`, `chemlib_simp`,
  `positivity` and `fun_prop` extensions, and `chemlib_auto`.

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
python3 -B scripts/check_repo.py   # catalog, audit anchors, source policy, axioms, hygiene
```

`check_repo.py` runs standalone against the local Git history. Additional checks:
`python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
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
  version = {0.26.0},
  year = {2026},
  url = {https://github.com/FormalChem/chemlib},
  license = {Apache-2.0}
}
```

Licensed under Apache-2.0; see [`LICENSE`](LICENSE).
