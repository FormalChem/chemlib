/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Init

/-!
# Formalization metadata and verification status

## Physical Scope

- **Premise structure**: `FormalizationMeta` (6 local fields — `id`, `domain`, `kind`, `status`,
  `axioms`, `reference`; no parent).
- **Physical idealizations**: The record classifies formalizations and introduces no physical law.
- **Validity regime**: All combinations of the finite status and axiom tags are representable. No
  numerical scale applies.
- **Failure modes**: A pending axiom profile prevents a positive flag even with a proved status.
- **Regime-independent results**: The flag is a Boolean conjunction computed solely from the two
  tags.
-/

@[expose] public section

namespace Chemlib.Meta

/-- Subject area of a formalization entry. -/
inductive Domain
  | foundations | structure | quantumChemistry | thermodynamics | statisticalMechanics
  | kinetics | surfaceAndCatalysis | electrochemistry | materialsAndSolidState
  | organicAndInorganic | biochemistry | dynamics
  | analyticalChemistry | polymerAndSoftMatter | chemicalEngineering
  | spectroscopyAndPhotochemistry | nuclearAndRadiochemistry
  | computationalChemistry | environmentalAndGeochemistry | composition | bridges
  | megatheorems | «meta»
  deriving DecidableEq, Repr

/-- Role of an entry in the library. -/
inductive EntryKind
  | coreLibrary | paper | conjecture | comparator | megatheorem
  deriving DecidableEq, Repr

/-- Recorded stage of proof completion. -/
inductive ProofStatus
  | planned | inProgress | statementAudited | proved
  deriving DecidableEq, Repr

/-- Declared axiom dependencies of an entry. -/
inductive AxiomProfile
  | standardOnly | megatheorems | pendingProof
  deriving DecidableEq, Repr

/-- Registry metadata for a formalization entry. -/
structure FormalizationMeta where
  /-- Registry identifier. -/
  id : String
  /-- Subject classification. -/
  domain : Domain
  /-- Category of formalized artifact. -/
  kind : EntryKind
  /-- Recorded proof status. -/
  status : ProofStatus
  /-- Declared axiom profile. -/
  axioms : AxiomProfile
  /-- Optional source reference, empty by default. -/
  reference : String := ""
  deriving DecidableEq, Repr

/-- Compatibility flag for a recorded proof with a nonpending axiom profile, including
`megatheorems`. It only reads metadata and provides no evidence of kernel execution. -/
def FormalizationMeta.isDeclaredNonPending (m : FormalizationMeta) : Bool :=
  m.status == .proved && m.axioms != .pendingProof

/-- Whether the metadata declares a proof using only standard axioms. -/
def FormalizationMeta.isDeclaredStandardProved (m : FormalizationMeta) : Bool :=
  m.status == .proved && m.axioms == .standardOnly

theorem isDeclaredStandardProved_iff (m : FormalizationMeta) :
    m.isDeclaredStandardProved = true ↔ m.status = .proved ∧ m.axioms = .standardOnly := by
  simp [FormalizationMeta.isDeclaredStandardProved]

theorem isDeclaredStandardProved_megatheorems_false (m : FormalizationMeta)
    (ha : m.axioms = .megatheorems) : m.isDeclaredStandardProved = false := by
  simp [FormalizationMeta.isDeclaredStandardProved, ha]

theorem isDeclaredNonPending_proved_standard (m : FormalizationMeta)
    (hs : m.status = .proved) (ha : m.axioms = .standardOnly) :
    m.isDeclaredNonPending = true := by
  simp [FormalizationMeta.isDeclaredNonPending, hs, ha]

theorem isDeclaredNonPending_pending_false (m : FormalizationMeta) (ha : m.axioms = .pendingProof) :
    m.isDeclaredNonPending = false := by
  simp [FormalizationMeta.isDeclaredNonPending, ha]

end Chemlib.Meta
