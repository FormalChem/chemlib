/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Lean.Meta.Tactic.Simp.RegisterCommand

/-! # Chemistry simplification attributes -/

/-- Simplification attribute for unfolding SI physical dimension abbreviations. -/
register_simp_attr chemlib_dim

/-- Simplification attribute for canonical chemistry-domain normalization lemmas. -/
register_simp_attr chemlib_simp
