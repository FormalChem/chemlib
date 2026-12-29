/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.StoichTactics
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Chemlib.Foundations.ReactionBalancing
public import Chemlib.Kinetics.Network

/-! # Certificates for finite chemical reaction networks
## Physical Scope

- **Premise structure**: `CRNTactics` contains Lean metaprogramming declarations for the
  repository's formal syntax, attributes, simplification, or tactic interfaces.
- **Physical idealizations**: No physical model is introduced; behavior is determined by
  elaborator state, registered attributes, and explicit tactic hypotheses.
- **Validity regime**: The declarations apply to the imported Lean environment and the
  documented chemical expressions accepted by their types and typeclass instances.
- **Failure modes**: Missing imports, attributes, instances, or well-typed hypotheses
  prevent the corresponding elaboration, simplification, or tactic result.
- **Regime-independent results**: Soundness follows from Lean kernel checking of the
  generated terms and from the explicit propositions used by each tactic.
-/

@[expose] public section

namespace Chemlib.Meta.CRNTactics

open Chemlib.Foundations.Stoichiometry Chemlib.Foundations.ReactionBalancing
open Chemlib.Kinetics Chemlib.Kinetics.ReactionNetwork
open LinearMap Module Matrix

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- A lower bound on the species image matching the incidence rank certifies zero deficiency. -/
theorem deficiency_of_rank
    (h : finrank ℝ (LinearMap.range N.incidenceMap) ≤
      finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap))) : N.deficiency = 0 := by
  rw [deficiency, Submodule.finrank_eq_zero, inf_comm, ← disjoint_iff]
  rw [range_comp] at h
  exact Submodule.disjoint_ker_of_finrank_le _ h

/-- An injective complex map suffices even without computing either rank. -/
theorem deficiency_of_injective (h : Function.Injective N.complexMap) : N.deficiency = 0 := by
  rw [deficiency, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot.mpr h, bot_inf_eq]

/-- Opposite channels cancel even if they have different reaction labels. -/
theorem reverse_channels {r s : R} (ht : N.target r = N.source s)
    (hs : N.source r = N.target s) : N.rxnVec r + N.rxnVec s = 0 := by
  funext i
  simp only [Pi.add_apply, rxnVec, ht, hs, Pi.zero_apply]
  ring

/-- Full column rank of the complex matrix gives a lower bound on its image dimension. -/
theorem complex_rank_lower (h : Function.Injective N.complexMap) (k : ℕ)
    (hk : k ≤ Fintype.card C) : k ≤ finrank ℝ (LinearMap.range N.complexMap) := by
  rwa [LinearMap.finrank_range_of_inj h, Module.finrank_pi]

/-- The species image of the incidence map has the reaction vectors as columns. -/
theorem reaction_columns :
    N.complexMap.comp N.incidenceMap = columnMap N.rxnVec := by
  ext v i
  simp [complexMap_incidenceColumn]

/-- Independent reaction columns certify a lower bound on stoichiometric rank. -/
theorem reaction_rank_lower (h : Function.Injective (columnMap N.rxnVec)) (k : ℕ)
    (hk : k ≤ Fintype.card R) :
    k ≤ finrank ℝ (LinearMap.range (N.complexMap.comp N.incidenceMap)) := by
  rwa [reaction_columns, LinearMap.finrank_range_of_inj h, Module.finrank_pi]

open Lean Meta Elab Tactic

private meta abbrev Row := Array Rat

-- Reduce all pivot columns, including entries above each pivot.
private meta def kernelBasis (a : Array Row) (n : Nat) : Array Row := Id.run do
  let mut rows := a
  let mut pivots := #[]
  for j in [:n] do
    let k := pivots.size
    let some i := (Array.range rows.size).find? (fun i => i ≥ k && (rows[i]!)[j]! != 0)
      | continue
    let p := rows[i]!.map (· / (rows[i]!)[j]!)
    rows := rows.swapIfInBounds k i
    rows := rows.mapIdx fun l r =>
      if l == k then p else r.zipWith (fun x y => x - r[j]! * y) p
    pivots := pivots.push j
  let mut basis := #[]
  for j in [:n] do
    if pivots.contains j then continue
    let mut v := (Array.replicate n (0 : Rat)).set! j 1
    for i in [:pivots.size] do
      v := v.set! pivots[i]! (-(rows[i]!)[j]!)
    basis := basis.push v
  return basis

private meta def dot (x y : Row) : Rat := (x.zipWith (· * ·) y).foldl (· + ·) 0

-- Fourier–Motzkin elimination for strict homogeneous inequalities A x > 0.
-- Each normalized lower bound must be strictly below every upper bound.
private meta def interior : Nat → Array Row → Option Row
  | 0, rows => if rows.isEmpty then some #[] else none
  | k + 1, rows => do
    let mut lower : Array Row := #[]
    let mut upper : Array Row := #[]
    let mut rest : Array Row := #[]
    for r in rows do
      let c := r[k]!
      if c == 0 then rest := rest.push r.pop
      else
        let b := r.pop.map (· / (-c))
        if c > 0 then lower := lower.push b else upper := upper.push b
    for l in lower do
      for u in upper do rest := rest.push (u.zipWith (· - ·) l)
    let x ← interior k rest
    let y := match (lower.map (dot x)).max?, (upper.map (dot x)).min? with
      | some l, some u => (l + u) / 2
      | some l, none => l + 1
      | none, some u => u - 1
      | none, none => 0
    return x.push y

private meta def witness (a : Array Row) (n : Nat) (positive : Bool) : MetaM Row := do
  let basis := kernelBasis a n
  unless positive do
    let some v := basis[0]? | throwError "chemlib_crn: trivial kernel"
    return v
  let rows := (Array.range n).map fun i => basis.map (·[i]!)
  let some x := interior basis.size rows
    | throwError "chemlib_crn: no strictly positive kernel vector"
  return rows.map (dot x)

-- Clearing denominators also keeps the reflected proof terms small.
private meta def vectorExpr (field : Expr) (v : Row) : MetaM Expr := do
  let d := v.foldl (fun l q => Nat.lcm l q.den) 1
  let mut t := mkApp (mkConst ``Matrix.vecEmpty [.zero]) field
  for q in v.reverse do
    let z := q.num * (d / q.den : Nat)
    let x ← mkNumeral field z.natAbs
    let y ← if z < 0 then mkAppM ``Neg.neg #[x] else pure x
    t ← mkAppM ``Matrix.vecCons #[y, t]
  return t

private meta def finSize (t : Expr) : MetaM Nat := do
  let t ← whnf t
  unless t.isAppOf ``Fin do throwError "chemlib_crn: expected Fin, got {t}"
  let some n ← getNatValue? t.appArg! | throwError "chemlib_crn: unknown Fin size"
  return n

private meta def coefficient (ctx : MkSimpContextResult) (e : Expr) : MetaM Rat := do
  let r ← simp e ctx.ctx ctx.simprocs
  try
    let some q := (← Mathlib.Meta.NormNum.derive (u := .zero) (α := ← inferType r.1.expr)
      r.1.expr).toRat | failure
    return q
  catch _ => throwError "chemlib_crn: expected a rational coefficient, got {r.1.expr}"

-- Gather concrete matrix and network definitions to unfold during reflection and replay.
private meta def dataDefs (e : Expr) : MetaM (Array Ident) := do
  let mut defs := #[]
  for name in e.getUsedConstants do
    let some (.defnInfo info) := (← getEnv).find? name | continue
    if info.type.isAppOf ``ReactionNetwork || info.type.isAppOf ``Matrix ||
        info.type.isAppOf ``StoichMatrix || info.type.isAppOf ``ElementMatrix ||
        (info.type.isForall && info.type.bindingDomain!.isAppOf ``Fin &&
          info.type.bindingBody!.isForall) then
      defs := defs.push (mkIdent (privateToUserName name))
  return defs

private meta def checkSide (side x dom field : Expr) : MetaM Unit := do
  let zero ← mkNumeral field 0
  let entry := mkApp x (mkBVar 0)
  if side.isForall then
    let p := side.bindingBody!
    if side.bindingDomain! == dom && p.isAppOf ``LT.lt && p.appArg! == entry &&
        p.appFn!.appArg! == zero then return
  else if side.isAppOf ``_root_.Exists && side.appArg!.isLambda then
    let p := side.appArg!.bindingBody!
    if p.isAppOf ``Ne && p.appFn!.appArg! == entry && p.appArg! == zero then return
  else if side.isAppOf ``Ne && side.appFn!.appArg! == x then
    if ← isDefEq side.appArg! (← mkNumeral (← inferType x) 0) then return
  throwError "chemlib_crn: expected a nonzero or strictly positive vector"

private meta def balance (target : Expr) : TacticM Unit := do
  let ty := target.appFn!.appArg!
  let pred := target.appArg!
  let .forallE _ dom field _ ← whnf ty | throwError "chemlib_crn: expected a vector"
  let n ← finSize dom
  unless field.isConstOf ``Rat || field.isConstOf ``Real do
    throwError "chemlib_crn: expected rational or real entries"
  let defs ← dataDefs target
  let ctx ← mkSimpContext (← `(tactic| simp [rxnVec, $[$defs:ident],*])) false
  let (v, nonzero) ← withLocalDeclD `v ty fun x => do
    let body := (mkApp pred x).headBeta
    unless body.isAppOf ``And do throwError "chemlib_crn: expected a constrained kernel"
    let side := body.appFn!.appArg!
    checkSide side x dom field
    let .forallE _ ix eq _ := body.appArg! | throwError "chemlib_crn: expected balance rows"
    let m ← finSize ix
    let some (_, lhs, rhs) := eq.eq? | throwError "chemlib_crn: expected a balance equation"
    unless lhs.isAppOf ``Finset.sum && lhs.appFn!.appArg!.isAppOf ``Finset.univ &&
        (← isDefEq rhs (← mkNumeral field 0)) do
      throwError "chemlib_crn: expected a sum over all coordinates equal to zero"
    let mut a := #[]
    for i in [:m] do
      let f := lhs.appArg!.instantiate1 (← mkNumeral ix i)
      let mut row := #[]
      for j in [:n] do
        let col ← mkNumeral dom j
        let term := (mkApp f col).headBeta
        unless term.isAppOf ``HMul.hMul do throwError "chemlib_crn: expected a product"
        let l := term.appFn!.appArg!
        let r := term.appArg!
        let c ← if l == mkApp x col then pure r else if r == mkApp x col then pure l
          else throwError "chemlib_crn: expected a linear summand"
        row := row.push (← coefficient ctx c)
      a := a.push row
    let v ← witness a n side.isForall
    return (← vectorExpr field v, v.findIdx? (· != 0))
  let sub ← mkFreshExprSyntheticOpaqueMVar (mkApp pred v).headBeta
  (← getMainGoal).assign (mkApp4 (mkConst ``Exists.intro [.succ .zero]) ty pred v sub)
  replaceMainGoal [sub.mvarId!]
  let idx := Syntax.mkNumLit (toString (nonzero.getD 0))
  evalTactic (← `(tactic| (
    constructor
    · first
      | intro i; fin_cases i <;> norm_num
      | exact ⟨$idx, by norm_num⟩
      | intro h; have h' := congrFun h $idx; norm_num at h'
    · intro i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, rxnVec, $[$defs:ident],*])))

private meta def injective (net : Expr) : TacticM Unit := do
  let m ← finSize (← inferType net).getAppArgs[0]!
  let defs ← dataDefs net
  evalTactic (← `(tactic| (intro x y h; funext i)))
  for j in [:m] do
    let idx := Syntax.mkNumLit (toString j)
    evalTactic (← `(tactic| have := congrFun h $idx))
  evalTactic (← `(tactic| (fin_cases i <;>
    simp [complexMap, columnMap, rxnVec, Fin.sum_univ_succ, $[$defs:ident],*] at * <;> linarith)))

private meta def networkGoal (t : Expr) : TacticM Unit := do
  if let some (_, lhs, _) := t.eq? then
    if lhs.isAppOf ``deficiency then
      if ← tryTactic (evalTactic (← `(tactic| solve
          | (apply deficiency_of_injective <;> assumption)
          | (apply deficiency_of_rank <;> first | assumption | omega)
          | (rw [deficiency, Submodule.finrank_eq_zero] <;> assumption)))) then return
      evalTactic (← `(tactic| apply deficiency_of_injective))
      return ← injective lhs.appArg!
  if t.isAppOf ``LE.le then
    if let some e := t.find? (·.isAppOf ``complexMap) then
      if (t.find? (·.isAppOf ``incidenceMap)).isSome then
        evalTactic (← `(tactic| (apply reaction_rank_lower; rotate_left; decide)))
      else
        evalTactic (← `(tactic| (apply complex_rank_lower; rotate_left; decide)))
      return ← injective e.appArg!
  unless (t.find? fun e => e.isConst && (
      Name.isPrefixOf ``ReactionNetwork e.constName! ||
      Name.isPrefixOf `Chemlib.Foundations.Stoichiometry e.constName! ||
      Name.isPrefixOf `Chemlib.Foundations.ReactionBalancing e.constName! ||
      e.isConstOf ``Matrix.mulVec || e.isConstOf ``dotProduct)).isSome do
    throwError "chemlib_crn: unsupported goal"
  evalTactic (← `(tactic| solve
      | (apply reverse_channels <;> first | assumption | rfl | symm <;> assumption)
      | (apply rxnVec_of_loop <;> first | assumption | rfl | symm <;> assumption)
      | (simp only [ElementBalanced, IsBalancedReaction, IsSteadyStateFlux, IsSiphon] <;>
          decide)
      | (rw [isSiphon_iff] <;> assumption)
      | (rw [elementBalanced_iff_mul_eq_zero] <;> assumption)
      | (rw [isBalancedReaction_iff_mulVec_eq_zero] <;> assumption)
      | (rw [isSteadyStateFlux_iff_mulVec_eq_zero] <;> assumption)
      | (apply conserved_extent <;> assumption)
      | (apply balanced_extent <;> assumption)
      | chemlib_stoich))

/-- Compute finite balance and conservation witnesses or check a network certificate. -/
elab (name := chemlibCrn) "chemlib_crn" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  focus do
    if t.isAppOf ``_root_.Exists then balance t
    else
      try networkGoal t
      catch _ => throwError "chemlib_crn: unsupported goal or no network certificate"
    unless (← getUnsolvedGoals).isEmpty do
      throwError "chemlib_crn: unable to certify the proposed witness"

end Chemlib.Meta.CRNTactics
