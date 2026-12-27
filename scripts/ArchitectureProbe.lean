/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
-- architecture_metrics.py prepends the module header and full imports.
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Match proof boundaries to the declaration ranges stored by Lean.
partial def emitValues (out : IO.FS.Handle) (m : String) (fm : FileMap)
    (stx : Syntax) : IO Unit := do
  if stx.getKind == ``Parser.Command.declValSimple ||
      stx.getKind == ``Parser.Command.declValEqns ||
      stx.getKind == ``Parser.Command.whereStructInst then
    let some p := stx.getPos? | return
    let pos := fm.toPosition p
    out.putStrLn (Json.arr #[toJson m, toJson pos.line, toJson pos.column]).compress
    return
  for arg in stx.getArgs do emitValues out m fm arg

run_cmd do
  let env ← getEnv
  let some path ← IO.getEnv "GRAPH" | return
  let out ← IO.FS.Handle.mk path .write
  let owner := fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let ours := fun (m : Name) => (`Chemlib).isPrefixOf m
  let refs (e : Expr) := (e.getUsedConstants.filter fun n => (owner n).any ours).map toString
  for m in env.header.moduleNames, data in env.header.moduleData do
    out.putStrLn (toJson (m.toString, data.imports.map (·.module.toString))).compress
  for m in env.header.moduleNames do
    unless ours m do continue
    let file := m.toString.replace "." "/" ++ ".lean"
    let src ← IO.FS.readFile file
    -- Re-open notation scopes when parsing imported source without re-elaborating it.
    let mut opened := #[Name.anonymous]
    for line in src.splitOn "\n" do
      if line.trimAscii.startsWith "open " then
        for word in (line.splitOn " ").drop 1 do
          if !word.isEmpty && word != "scoped" && word != "in" then
            for ns in opened do
              let candidate := ns ++ word.toName
              if env.isNamespace candidate then
                activateScoped candidate
                opened := opened.push candidate
                break
    let parseEnv ← getEnv
    setEnv env
    let ctx := Parser.mkInputContext src file
    let (_, initial, _) ← Parser.parseHeader ctx
    let mut state := initial
    repeat
      let (cmd, next, _) := Parser.parseCommand ctx { env := parseEnv, options := {} } state {}
      if Parser.isTerminalCommand cmd then break
      emitValues out m.toString ctx.fileMap cmd
      state := next
  liftTermElabM do
    for (n, c) in env.constants.map₁ do
      let some m := owner n | continue
      unless ours m do continue
      let kind := match c with
        | .defnInfo v => if v.hints matches .abbrev then "abbrev" else "def"
        | .thmInfo _ => "thm"
        | .inductInfo _ => if isClass env n then "class" else
            if isStructure env n then "struct" else "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | _ => "other"
      let inst := Meta.isInstanceCore env n
      let (binders, head, carrier, canonical) ← forallTelescope c.type fun xs body => do
        let mut bs := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isInstImplicit then
            let ty ← withReducible <| whnf d.type
            if let some h := ty.getAppFn.constName? then
              if (owner h).any ours then bs := bs.push h.toString
        let result ← if inst then withReducible (whnf body) else pure body
        let head := result.getAppFn.constName?.getD .anonymous
        let mut carrier := none
        let mut canonical := none
        if inst && (owner head).any ours then
          if let some a := result.getAppArgs[0]? then
            carrier := a.getAppFn.constName?.map toString
            let reduced ← withReducible <| whnf a
            let data := if reduced.isAppOfArity ``Subtype 2 then reduced.appFn!.appArg!
                        else reduced
            canonical := data.getAppFn.constName?.map toString
        pure (bs, head.toString, carrier, canonical)
      let mut fields := #[]
      if isStructure env n then
        for field in getStructureFields env n do
          let info := (getFieldInfo? env n field).get!
          let proj ← getConstInfo info.projFn
          let prop ← forallTelescope proj.type fun _ ty => isProp ty
          fields := fields.push (Json.arr #[toJson field.toString, toJson prop,
            toJson info.subobject?.isSome])
      let r ← findDeclarationRanges? n
      -- The constant type already accounts for the parameter types repeated by lambdas.
      -- Looking through those lambdas prevents a signature alone from earning reuse.
      let val ← (c.value? (allowOpaque := true)).mapM fun v =>
        lambdaTelescope v fun _ body => pure (refs body)
      out.putStrLn (Json.arr #[toJson n.toString, toJson m.toString, toJson kind,
        toJson (r.map fun x => #[x.selectionRange.pos.line, x.selectionRange.pos.column,
          x.range.endPos.line, x.range.endPos.column]),
        toJson binders, toJson head, toJson carrier, toJson canonical, toJson fields, toJson inst,
        toJson (refs c.type), toJson val, toJson (isPrivateName n),
        toJson (privateToUserName n).isInternal, toJson (env.isProjectionFn n)]).compress
  out.flush
