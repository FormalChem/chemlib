/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.MaxwellRelations
public import Chemlib.Meta.ThermoTactics
public import Chemlib.Meta.DomainSimpSets
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Maxwell relations at fixed composition
## Physical Scope

- **Premise structure**: `MaxwellTactics` contains Lean metaprogramming declarations for the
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

/-- Simplifications for Jacobians, Legendre transforms and signed partial derivatives. -/
register_simp_attr chemlib_maxwell_simp

namespace Chemlib.Meta.MaxwellTactics

open Chemlib.Meta.ThermoTactics

noncomputable section

/-- Potential in two natural coordinates and an amount coordinate. -/
abbrev Potential := ℝ → ℝ → ℝ → ℝ

/-- Derivative in the first coordinate at fixed second coordinate and amount. -/
def dX (f : Potential) (x y n : ℝ) : ℝ := deriv (fun t => f t y n) x

/-- Derivative in the second coordinate at fixed first coordinate and amount. -/
def dY (f : Potential) (x y n : ℝ) : ℝ := deriv (fun t => f x t n) y

open Chemlib.Thermodynamics.MaxwellRelations
open Filter Topology

/-- Twice continuous differentiability on the slice with fixed third coordinate. -/
abbrev SliceC2 (f : Potential) (x y n : ℝ) :=
  ContDiffAt ℝ 2 (fun z : ℝ × ℝ => f z.1 z.2 n) (x, y)

/-- Schwarz symmetry of the two coordinate derivatives on a smooth slice. -/
theorem SliceC2.symmetry {f : Potential} {x y n : ℝ} (h : SliceC2 f x y n) :
    dY (dX f) x y n = dX (dY f) x y n := by
  let F : Field := fun z => f z.1 z.2 n
  have hf : ContDiffAt ℝ 2 F (x, y) := h
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hx : DifferentiableAt ℝ (firstPartial F) (x, y) :=
    hd.clm_apply (differentiableAt_const _)
  have hy : DifferentiableAt ℝ (secondPartial F) (x, y) :=
    hd.clm_apply (differentiableAt_const _)
  have h₁ : (fun t => dX f x t n) =ᶠ[𝓝 y] (fun t => firstPartial F (x, t)) := by
    have ht : Tendsto (fun t => (x, t)) (𝓝 y) (𝓝 (x, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h'
    exact (firstPartial_eq_deriv _ _ (h'.differentiableAt (by decide))).symm
  have h₂ : (fun t => dY f t y n) =ᶠ[𝓝 x] (fun t => secondPartial F (t, y)) := by
    have ht : Tendsto (fun t => (t, y)) (𝓝 x) (𝓝 (x, y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h'
    exact (secondPartial_eq_deriv _ _ (h'.differentiableAt (by decide))).symm
  have e := mixedPartials_commute hf
  rw [secondPartial_eq_deriv _ _ hx, firstPartial_eq_deriv _ _ hy] at e
  exact h₁.deriv_eq.trans (e.trans h₂.deriv_eq.symm)

/-- Differentiate a negative conjugate in the first coordinate. -/
theorem dX_neg (f : Potential) (x y n : ℝ) : dX (-f) x y n = -dX f x y n :=
  deriv.fun_neg

/-- Differentiate a negative conjugate in the second coordinate. -/
theorem dY_neg (f : Potential) (x y n : ℝ) : dY (-f) x y n = -dY f x y n :=
  deriv.fun_neg

/-- Jacobian determinant from two rows of partial derivatives. -/
def jacobian (a b c d : ℝ) : ℝ := a * d - b * c

/-- The Jacobian of two identical rows vanishes. -/
theorem jacobian_self (a b : ℝ) : jacobian a b a b = 0 := by
  unfold jacobian
  ring

/-- The opposite row order cancels in a sum. -/
theorem jacobian_cancel (a b c d : ℝ) :
    jacobian a b c d + jacobian c d a b = 0 := by
  unfold jacobian
  ring

/-- The Jacobian of a composite is the product of the two Jacobians. -/
theorem jacobian_comp (a b c d e f g h : ℝ) :
    jacobian (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) =
      jacobian a b c d * jacobian e f g h := by
  unfold jacobian
  ring

/-- A work transform followed by the inverse heat transform recovers enthalpy. -/
theorem gibbs_add_heat (U T S p V : ℝ) :
    U - T * S + p * V + T * S = U + p * V := by ring

/-- Chemical potential at fixed natural coordinates. -/
def dN (f : Potential) (x y n : ℝ) : ℝ := deriv (f x y) n

/-- Exchange the second coordinate with amount for a first-coordinate chemical relation. -/
def xAmount (f : Potential) : Potential := fun x n y => f x y n

/-- Hold the first coordinate fixed for a second-coordinate chemical relation. -/
def yAmount (f : Potential) : Potential := fun y n x => f x y n

/-- Differentiation in amount preserves a conjugate's minus sign. -/
theorem dN_neg (f : Potential) (x y n : ℝ) : dN (-f) x y n = -dN f x y n :=
  deriv.fun_neg

/-- Chemical cross derivative with the first natural coordinate. -/
theorem chemicalX {f : Potential} {x y n : ℝ} (h : SliceC2 (xAmount f) x n y) :
    dX (dN f) x y n = dN (dX f) x y n := h.symmetry.symm

/-- Chemical cross derivative with the second natural coordinate. -/
theorem chemicalY {f : Potential} {x y n : ℝ} (h : SliceC2 (yAmount f) y n x) :
    dY (dN f) x y n = dN (dY f) x y n := h.symmetry.symm

/-- Conjugate fields in a chart. The signs belong to the energy differential. -/
structure Chart (f X Y μ : Potential) : Prop where
  first : X = dX f
  second : Y = dY f
  chemical : μ = dN f

variable {f T P S V μ : Potential} {x y n : ℝ}

/-- Internal energy in (S,V,n), with differential T dS − P dV + μ dn. -/
abbrev Internal (U T P μ : Potential) := Chart U T (-P) μ

/-- Enthalpy in (S,P,n), with differential T dS + V dP + μ dn. -/
abbrev Enthalpy (H T V μ : Potential) := Chart H T V μ

/-- Helmholtz energy in (T,V,n), with differential −S dT − P dV + μ dn. -/
abbrev Helmholtz (F S P μ : Potential) := Chart F (-S) (-P) μ

/-- Gibbs energy in (T,P,n), with differential −S dT + V dP + μ dn. -/
abbrev Gibbs (G S V μ : Potential) := Chart G (-S) V μ

/-- At fixed amount, (∂T/∂V)ₛ = −(∂P/∂S)ᵥ. -/
theorem internal_maxwell (c : Internal f T P μ) (h : SliceC2 f x y n) :
    dY T x y n = -dX P x y n := by rw [c.first, h.symmetry, ← c.second, dX_neg]

/-- At fixed amount, (∂T/∂P)ₛ = (∂V/∂S)ₚ. -/
theorem enthalpy_maxwell (c : Enthalpy f T V μ) (h : SliceC2 f x y n) :
    dY T x y n = dX V x y n := by rw [c.first, c.second, h.symmetry]

/-- At fixed amount, (∂S/∂V)ₜ = (∂P/∂T)ᵥ. -/
theorem helmholtz_maxwell (c : Helmholtz f S P μ) (h : SliceC2 f x y n) :
    dY S x y n = dX P x y n := by
  simpa only [← c.first, ← c.second, dY_neg, dX_neg, neg_inj] using h.symmetry

/-- At fixed amount, (∂S/∂P)ₜ = −(∂V/∂T)ₚ. -/
theorem gibbs_maxwell (c : Gibbs f S V μ) (h : SliceC2 f x y n) :
    dY S x y n = -dX V x y n := by
  rw [neg_eq_iff_eq_neg.mp c.first, c.second, dY_neg, h.symmetry]

/-- Gibbs chemical potential has pressure derivative equal to partial molar volume. -/
theorem gibbs_volume (c : Gibbs f S V μ) (h : SliceC2 (yAmount f) y n x) :
    dY μ x y n = dN V x y n := by rw [c.chemical, c.second, chemicalY h]

/-- Gibbs chemical potential has temperature derivative equal to minus partial molar entropy. -/
theorem gibbs_entropy (c : Gibbs f S V μ) (h : SliceC2 (xAmount f) x n y) :
    dX μ x y n = -dN S x y n := by rw [c.chemical, chemicalX h, ← c.first, dN_neg]

/-- Pointwise Legendre square evaluated at a common thermodynamic state. -/
structure Legendre (U H F G t s p v : ℝ) : Prop where
  enthalpy : H = U + p * v
  helmholtz : F = U - t * s
  gibbs : G = H - t * s

/-- The fourth edge of the Legendre square follows from the other three. -/
theorem Legendre.work {U H F G t s p v : ℝ} (h : Legendre U H F G t s p v) :
    G = F + p * v := by rw [h.gibbs, h.enthalpy, h.helmholtz]; ring

/-- Recover the internal energy by undoing both transforms. -/
theorem Legendre.inverse {U H F G t s p v : ℝ} (h : Legendre U H F G t s p v) :
    U = G + t * s - p * v := by rw [h.gibbs, h.enthalpy]; ring

/-- Reversing the output coordinates reverses orientation. -/
theorem jacobian_swap (a b c d : ℝ) : jacobian a b c d = -jacobian c d a b := by
  unfold jacobian
  ring

/-- Recover the outer determinant in a nonsingular intermediate chart. -/
theorem jacobian_ratio (a b c d e f g h : ℝ) (hne : jacobian e f g h ≠ 0) :
    jacobian (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) /
      jacobian e f g h = jacobian a b c d := by rw [jacobian_comp, mul_div_cancel_right₀ _ hne]

/-- Determinant of the inverse matrix in adjugate coordinates. -/
theorem jacobian_inverse (a b c d : ℝ) (hne : jacobian a b c d ≠ 0) :
    jacobian (d / jacobian a b c d) (-b / jacobian a b c d)
      (-c / jacobian a b c d) (a / jacobian a b c d) = (jacobian a b c d)⁻¹ := by
  rw [inv_eq_one_div, eq_div_iff hne]
  unfold jacobian at *
  field_simp
  rw [mul_comm d a, div_self hne]

/-- Implicit slope dx/dy at fixed z, given the x and y slices of a level function.
This is the solution of Fₓ dx + Fᵧ dy = 0 when Fₓ is nonzero. -/
def slope (fx fy : ℝ → ℝ) (x y : ℝ) : ℝ := -deriv fy y / deriv fx x

/-- Evaluate the implicit slope from the derivatives of the coordinate slices. -/
theorem slope_value {fx fy : ℝ → ℝ} {x y a b : ℝ}
    (hx : HasDerivAt fx a x) (hy : HasDerivAt fy b y) :
    slope fx fy x y = -b / a := by rw [slope, hx.deriv, hy.deriv]

/-- Cyclic rule for the three coordinate slices at a regular point of a level surface. -/
theorem cyclic {fx fy fz : ℝ → ℝ} {x y z a b c : ℝ}
    (hx : HasDerivAt fx a x) (hy : HasDerivAt fy b y) (hz : HasDerivAt fz c z)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    slope fx fy x y * slope fy fz y z * slope fz fx z x = -1 := by
  simp only [slope, hx.deriv, hy.deriv, hz.deriv]
  field_simp

end

open Lean Meta Elab Tactic

private meta def hasPartial (e : Expr) : Bool :=
  (e.find? fun t => t.isAppOf ``dX || t.isAppOf ``dY || t.isAppOf ``dN).isSome

-- Scalar V30 expressions have no named potential head. Recognize the work/heat term
-- structurally, independently of the binder names.
private meta def transform (e : Expr) : Bool :=
  (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6) &&
    e.appArg!.isAppOfArity ``HMul.hMul 6

private meta def hasTransform (e : Expr) : Bool := (e.find? transform).isSome

/-- Recover a conjugate field from its signed coefficient. -/
theorem unsignedField {a b : Potential} (h : -a = b) : a = -b :=
  neg_eq_iff_eq_neg.mp h

private meta def signedRule (proof : Expr) : MetaM Expr := do
  let some (_, lhs, _) := (← inferType proof).eq? | return proof
  if lhs.isAppOf ``Neg.neg then
    return ← mkAppM ``unsignedField #[proof]
  return proof

private meta structure Evidence where
  rules : SimpTheorems := {}
  derivatives : Array Expr := #[]
  nonzero : Array Expr := #[]
  transforms : Array Expr := #[]

private meta def Evidence.insert (ev : Evidence) (proof : Expr) : MetaM Evidence := do
  let rules ← ev.rules.add (.other (← mkFreshId)) #[] proof
  return { ev with rules }

-- Only specialize symmetry at witnessed points. Permuting coordinates changes the
-- argument order, so also instantiate the corresponding chemical cross derivative.
private meta def collect (target : Expr) : MetaM Evidence := do
  let mut ev : Evidence := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.consumeMData
    let h := decl.toExpr
    if ty.isAppOf ``SliceC2 then
      ev ← ev.insert (← mkAppM ``SliceC2.symmetry #[h])
      let pot := ty.getAppArgs[0]!
      if pot.isAppOf ``xAmount then ev ← ev.insert (← mkAppM ``chemicalX #[h])
      if pot.isAppOf ``yAmount then ev ← ev.insert (← mkAppM ``chemicalY #[h])
    else if [``Chart, ``Internal, ``Enthalpy, ``Helmholtz, ``Gibbs].any ty.isAppOf then
      for proj in [``Chart.first, ``Chart.second, ``Chart.chemical] do
        ev ← ev.insert (← signedRule (← mkAppM proj #[h]))
    else if ty.isAppOf ``Legendre then
      ev := { ev with transforms := ev.transforms ++ ty.getAppArgs }
      for proj in [``Legendre.enthalpy, ``Legendre.helmholtz, ``Legendre.gibbs] do
        ev ← ev.insert (← mkAppM proj #[h])
    else if ty.isAppOf ``HasDerivAt then
      ev := { ev with derivatives := ev.derivatives.push h }
    else if let some (_, a, b) := ty.ne? then
      if b.isAppOf ``OfNat.ofNat && b.getAppArgs[1]!.rawNatLit? == some 0 then
        ev := { ev with nonzero := ev.nonzero.push a }
    else if let some (_, a, b) := ty.eq? then
      if a.isFVar && transform b then
        ev := { ev with transforms := ev.transforms.push a }
      if b.isFVar && transform a then
        ev := { ev with transforms := ev.transforms.push b }
      if a.isFVar && (hasPartial b || transform b) then
        ev ← ev.insert h
      else if b.isFVar && (hasPartial a || transform a) then
        ev ← ev.insert (← mkAppM ``Eq.symm #[h])
  if hasPartial target then
    for rule in [``dX_neg, ``dY_neg, ``dN_neg, ``neg_neg] do
      ev := { ev with rules := ← ev.rules.addConst rule }
  return ev

-- Match a slice by both function and point. Unrelated regularity assumptions cannot
-- authorize cancellation, even when there are three or more of them.
private meta def regularSlice (ev : Evidence) (fn point : Expr) : MetaM Expr := do
  for h in ev.derivatives do
    let args := (← inferType h).getAppArgs
    let i := args.size
    if args[i-3]! == fn && args[i-1]! == point && ev.nonzero.contains args[i-2]! then
      return h
  throwError "chemlib_maxwell: missing derivative or nonzero witness for {fn} at {point}"

private meta def slopeRules (target : Expr) (ev : Evidence) : MetaM Evidence := do
  let (_, result) ← StateT.run (s := ev) (m := MetaM) do
    target.forEach fun e => do
      unless e.isAppOfArity ``slope 4 do return
      let args := e.getAppArgs
      let hx ← liftM <| regularSlice ev args[0]! args[2]!
      let hy ← liftM <| regularSlice ev args[1]! args[3]!
      let proof ← liftM <| mkAppM ``slope_value #[hx, hy]
      let current : Evidence ← get
      set (← liftM <| current.insert proof)
  return result

private meta def normalize (ev : Evidence) : TacticM Unit := do
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ev.rules])
  liftMetaTactic fun goal => do
    let (result, _) ← simpGoal goal ctx
    return result.toList.map Prod.snd

/-- Decide signed Maxwell and Legendre identities, regular implicit slopes and Jacobians.
The local chart fixes the conjugate signs. Mixed derivatives require pointwise evidence. -/
elab (name := chemlibMaxwell) "chemlib_maxwell" : tactic => focus <| withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let ev ← collect target
  if target.isAppOf ``HasDerivAt then
    unless ev.derivatives.isEmpty || ev.nonzero.isEmpty do
      if ← tryTactic (withoutRecover (evalTactic
          (← `(tactic| solve | apply gibbs_helmholtz <;> assumption)))) then return
    throwTacticEx `chemlib_maxwell goal "expected Gibbs derivative, enthalpy and T ≠ 0"
  if target.isAppOf ``Iff && hasTransform target then
    evalTactic (← `(tactic| solve | apply gibbs_iff <;> assumption))
    return
  let some (α, lhs, rhs) := target.eq? | throwError "expected a thermodynamic equality"
  let jac := (target.find? (·.isAppOf ``jacobian)).isSome
  let cycle := (target.find? (·.isAppOf ``slope)).isSome
  let scalar := hasTransform target &&
    ev.transforms.any fun a => (target.find? (· == a)).isSome
  if α.isConstOf ``Real && !scalar && !jac && !cycle && !hasPartial target &&
      (hasTransform lhs || hasTransform rhs) then
    evalTactic (← `(tactic| solve
      | apply gibbs_transforms | apply gibbs_add_heat
      | apply helmholtz_add_heat | apply enthalpy_sub_work
      | symm; first | apply gibbs_transforms | apply gibbs_add_heat
                     | apply helmholtz_add_heat | apply enthalpy_sub_work))
    return
  unless α.isConstOf ``Real && (hasPartial target || jac || cycle || scalar) do
    throwTacticEx `chemlib_maxwell goal "expected partials, Legendre terms, slopes or Jacobians"
  normalize (← if cycle then slopeRules target ev else pure ev)
  if (← getGoals).isEmpty then return
  if cycle then
    evalTactic (← `(tactic| solve | field_simp (disch := assumption) <;> ring1))
    return
  if jac then
    if !ev.nonzero.isEmpty then
      if ← tryTactic (withoutRecover (evalTactic (← `(tactic| solve
          | apply jacobian_ratio <;> assumption
          | apply jacobian_inverse <;> assumption
          | field_simp (disch := assumption) <;> unfold jacobian <;> ring1)))) then return
    evalTactic (← `(tactic| solve | unfold jacobian <;> ring1))
  else
    evalTactic (← `(tactic| ring1))

end Chemlib.Meta.MaxwellTactics
