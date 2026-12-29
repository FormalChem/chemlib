module
public import Chemlib.QuantumChemistry.Operators.HamiltonianModels
public import Chemlib.QuantumChemistry.Operators.HamiltonianClass

public import Chemlib.QuantumChemistry.LaguerrePoly
public import Chemlib.Foundations.Units
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Foundations.Premises

/-!
# Hydrogenic bound states

The reduced three-dimensional radial equation uses the measure dr and the regular
boundary condition at zero. We construct the nonrelativistic discrete eigenfamily,
prove radial orthogonality at fixed angular momentum and compute the virial ratio.
Shell counts use the magnetic multiplicities and optional spin doubling. Completeness,
operator-domain classification and continuum scattering states are outside this result.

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

namespace Chemlib.QuantumChemistry.Hydrogen

open Polynomial Real MeasureTheory Set Filter
open scoped Topology
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises

/-- Positive nuclear charge number, Bohr radius and kinetic coefficient ℏ²/(2μ). -/
structure Atom where
  /-- Nuclear charge in units of the elementary charge. -/
  Z : ℝ
  /-- Reduced-mass Bohr radius. -/
  a₀ : ℝ
  /-- Kinetic coefficient. -/
  c : ℝ
  /-- Attractive Coulomb interaction. -/
  charge : 0 < Z
  /-- Positive length scale. -/
  radius : 0 < a₀
  /-- Positive kinetic scale. -/
  kinetic : 0 < c

namespace Atom

variable (A : Atom)

/-- Coulomb strength in inverse length units. -/
def g : ℝ := A.Z / A.a₀

/-- Exponential decay rate. -/
def d (n : ℕ) : ℝ := A.g / n

/-- Positive decay at an admissible shell. -/
theorem decay {n : ℕ} (hn : 0 < n) : 0 < A.d n :=
  div_pos (div_pos A.charge A.radius) (by positivity)

/-- Polynomial part after removing the regular power of r. -/
def core (n l : ℕ) : ℝ[X] :=
  (Laguerre.L (n - l - 1) (2 * l + 1)).comp (C (2 * A.d n) * X)

/-- Polynomial factor of the reduced wave function. -/
def poly (n l : ℕ) : ℝ[X] := X ^ (l + 1) * A.core n l

/-- Reduced radial wave function, up to a normalization constant. -/
def u (n l : ℕ) (r : ℝ) : ℝ := (A.poly n l).eval r * exp (-A.d n * r)

/-- Explicit radial formula. -/
theorem radial (n l : ℕ) (r : ℝ) :
    A.u n l r = r ^ (l + 1) * exp (-A.d n * r) *
      (Laguerre.L (n - l - 1) (2 * l + 1)).eval (2 * A.d n * r) := by
  simp [u, poly, core, eval_comp]
  ring

/-- Derivative with the same exponential factor removed. -/
def slope (n l : ℕ) : ℝ[X] := derivative (A.poly n l) - C (A.d n) * A.poly n l

private theorem diff (p : ℝ[X]) (b r : ℝ) :
    HasDerivAt (fun t => p.eval t * exp (-b * t))
      ((derivative p - C b * p).eval r * exp (-b * r)) r := by
  convert (p.hasDerivAt r).mul ((hasDerivAt_id' r).const_mul (-b)).exp using 1
  simp
  ring

/-- First radial derivative, including at zero. -/
theorem du (n l : ℕ) :
    deriv (A.u n l) = fun r => (A.slope n l).eval r * exp (-A.d n * r) :=
  funext fun r => (diff (A.poly n l) (A.d n) r).deriv

/-- Smoothness needed for the radial Green identity. -/
theorem smooth (n l : ℕ) (r : ℝ) :
    HasDerivAt (A.u n l) (deriv (A.u n l) r) r ∧
    HasDerivAt (deriv (A.u n l)) (deriv (deriv (A.u n l)) r) r := by
  constructor
  · exact (diff (A.poly n l) (A.d n) r).differentiableAt.hasDerivAt
  · rw [du]
    exact (diff (A.slope n l) (A.d n) r).differentiableAt.hasDerivAt

private theorem power (l : ℕ) (r : ℝ) :
    r * (derivative (X ^ l : ℝ[X])).eval r = l * r ^ l := by
  cases l with
  | zero => simp
  | succ l => rw [derivative_pow_succ]; simp [pow_succ]; ring

/-- Radial equation in inverse squared length units. -/
theorem equation {n l : ℕ} (hn : l + 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (A.u n l)) r =
      (l * (l + 1 : ℝ) / r ^ 2 - 2 * A.g / r + A.d n ^ 2) * A.u n l r := by
  rw [du, (diff (A.slope n l) (A.d n) r).deriv]
  have hg : A.g = (n : ℝ) * A.d n := by
    have hp : 0 < n := by omega
    unfold d
    field_simp
  have hk : ((n - l - 1 : ℕ) : ℝ) = n - (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have h := Laguerre.ode (n - l - 1) (2 * l + 1) (2 * A.d n * r)
  rw [hk] at h
  push_cast at h
  rw [hg]
  simp only [u, slope, poly, core, map_sub, derivative_mul, derivative_pow_succ,
    derivative_comp, derivative_X, derivative_C, map_add, zero_mul, mul_one, zero_add,
    eval_sub, eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_pow]
  rw [pow_succ r l]
  apply mul_left_cancel₀ hr.ne'
  have h₁ : r * (l * (l + 1 : ℝ) / r ^ 2 - 2 * A.g / r + A.d n ^ 2) * r =
      l * (l + 1 : ℝ) - 2 * A.g * r + A.d n ^ 2 * r ^ 2 := by field_simp
  rw [hg] at h₁
  linear_combination
    -(r ^ l * (Laguerre.L (n - l - 1) (2 * l + 1)).eval (2 * A.d n * r) *
      exp (-A.d n * r)) * h₁ +
    (2 * A.d n * r * r ^ l * exp (-A.d n * r)) * h +
    ((l + 1 : ℝ) * (Laguerre.L (n - l - 1) (2 * l + 1)).eval (2 * A.d n * r) *
      exp (-A.d n * r)) * power l r

/-- Radial kinetic energy, including the centrifugal term. -/
def T (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  A.c * (-deriv (deriv f) r + l * (l + 1 : ℝ) / r ^ 2 * f r)

/-- Coulomb potential energy. -/
def V (r : ℝ) : ℝ := -2 * A.c * A.g / r

/-- Reduced radial Coulomb Hamiltonian on the positive half-line. -/
def H (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ := A.T l f r + A.V r * f r

/-- Rydberg energy for the chosen mass. -/
def Ry : ℝ := A.c / A.a₀ ^ 2

/-- Bound-state energy. -/
def E (n : ℕ) : ℝ := -A.c * A.d n ^ 2

/-- The Bohr formula is total since Lean sets `x / 0 = 0` at `n = 0`.
Physical bound states require `n ≥ 1`, ensured by `l + 1 ≤ n` in `eigenfunction`. -/
theorem bohr (n : ℕ) : A.E n = -A.Z ^ 2 * A.Ry / n ^ 2 := by
  unfold E d g Ry
  ring_nf

/-- Each regular admissible radial wave function satisfies the eigenvalue equation. -/
theorem eigenfunction {n l : ℕ} (hn : l + 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    A.H l (A.u n l) r = A.E n * A.u n l r := by
  unfold H T V E
  rw [A.equation hn hr]
  ring

/-- Energy in terms of reduced mass, elementary charge, permittivity and reduced
Planck constant, using the corresponding Bohr radius and kinetic coefficient.
The bound-state interpretation requires `n ≥ 1`. At `n = 0`, Lean's `x / 0 = 0` convention
extends the algebraic formula to zero. -/
theorem physical_energy (n : ℕ) {μ e ε ħ : ℝ} (hμ : 0 < μ) (he : 0 < e)
    (hε : 0 < ε) (hħ : 0 < ħ) (ha : A.a₀ = 4 * π * ε * ħ ^ 2 / (μ * e ^ 2))
    (hc : A.c = ħ ^ 2 / (2 * μ)) :
    A.E n = -(μ * A.Z ^ 2 * e ^ 4) / (32 * π ^ 2 * ε ^ 2 * ħ ^ 2 * n ^ 2) := by
  rw [bohr, Ry, ha, hc]
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  ring

/-- Products of two reduced states are absolutely integrable. -/
theorem product_integrable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (l : ℕ) :
    IntegrableOn (fun r => A.u n l r * A.u m l r) (Ioi 0) := by
  convert Laguerre.integrable_exp (A.poly n l * A.poly m l)
    (add_pos (A.decay hn) (A.decay hm)) using 1
  ext r
  rw [u, u, eval_mul, neg_add, add_mul, exp_add]
  ring

/-- Square integrability in the reduced radial measure. -/
theorem square_integrable {n : ℕ} (hn : 0 < n) (l : ℕ) :
    IntegrableOn (fun r => (A.u n l r) ^ 2) (Ioi 0) := by
  simpa only [sq] using A.product_integrable hn hn l

private theorem boundary (p : ℝ[X]) (h0 : p.eval 0 = 0) {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt (fun t => p.eval t * exp (-b * t)) (f r) r) :
    (∫ r in Ioi 0, f r) = 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (diff p b 0).continuousAt.continuousWithinAt hd hi (Laguerre.limit_exp p hb)
  simpa [h0] using h

/-- Radial Green identity. The Wronskian vanishes at both endpoints. -/
theorem orthogonal {n m l : ℕ} (hn : l + 1 ≤ n) (hm : l + 1 ≤ m) (hne : n ≠ m) :
    (∫ r in Ioi 0, A.u n l r * A.u m l r) = 0 := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  have hd : A.d n ^ 2 - A.d m ^ 2 ≠ 0 := by
    have he : A.d n ≠ A.d m := by
      unfold d
      have hg : 0 < A.g := div_pos A.charge A.radius
      intro h
      apply hne
      exact_mod_cast mul_left_cancel₀ hg.ne' ((div_eq_div_iff
        (by positivity : (n : ℝ) ≠ 0) (by positivity : (m : ℝ) ≠ 0)).mp h).symm
    exact sub_ne_zero.mpr (fun h => he ((sq_eq_sq₀ (A.decay hn').le (A.decay hm').le).mp h))
  let p := A.slope n l * A.poly m l - A.poly n l * A.slope m l
  have he : (fun t => p.eval t * exp (-(A.d n + A.d m) * t)) =
      fun t => deriv (A.u n l) t * A.u m l t - A.u n l t * deriv (A.u m l) t := by
    ext t
    rw [du, du, neg_add, add_mul, exp_add]
    simp only [p, eval_sub, eval_mul, u]
    ring
  have hi := (A.product_integrable hn' hm' l).const_mul (A.d n ^ 2 - A.d m ^ 2)
  have h := boundary p (by simp [p, poly]) (add_pos (A.decay hn') (A.decay hm')) hi
  rw [integral_const_mul] at h
  apply (mul_eq_zero.mp (h ?_)).resolve_left hd
  intro r hr
  rw [he]
  obtain ⟨f, f'⟩ := A.smooth n l r
  obtain ⟨g, g'⟩ := A.smooth m l r
  convert (f'.mul g).sub (f.mul g') using 1
  rw [A.equation hn hr, A.equation hm hr]
  ring


private theorem origin (k a : ℕ) : 0 < (Laguerre.L k a).eval 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h := Laguerre.raise_eq k a 0
    simp only [sub_zero, zero_mul, add_zero] at h
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos (by positivity) (ih (a + 1)) :
      0 < (k + 1 : ℝ) * (Laguerre.L (k + 1) a).eval 0) (by positivity)

/-- Every admissible wave function has nonzero norm. -/
theorem norm_pos {n : ℕ} (hn : 0 < n) (l : ℕ) :
    0 < ∫ r in Ioi 0, (A.u n l r) ^ 2 := by
  have h0 : 0 < (A.core n l).eval 0 := by
    simpa [core, eval_comp] using origin (n - l - 1) (2 * l + 1)
  have hnear := ((A.core n l).hasDerivAt 0).continuousAt.eventually
    (lt_mem_nhds h0)
  obtain ⟨r, hr, hp⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hu : 0 < A.u n l r := by
    unfold u poly
    rw [eval_mul, eval_pow, eval_X]
    exact mul_pos (mul_pos (pow_pos hr _) hp) (exp_pos _)
  have hc : Continuous (fun t => A.u n l t ^ 2) :=
    continuous_iff_continuousAt.mpr fun t => ((A.smooth n l t).1.continuousAt.pow 2)
  have ho := hc.isOpen_support
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg (A.u n l t)) (A.square_integrable hn l),
    Measure.restrict_apply ho.measurableSet]
  exact (ho.inter isOpen_Ioi).measure_pos volume ⟨r, (pow_pos hu 2).ne', hr⟩

private def quotientPoly (n l : ℕ) : ℝ[X] := X ^ l * A.core n l

private theorem remove_r (n l : ℕ) (r : ℝ) :
    A.u n l r = r * (A.quotientPoly n l).eval r * exp (-A.d n * r) := by
  simp [u, poly, quotientPoly, pow_succ]
  ring

private theorem potential_integrable {n : ℕ} (hn : 0 < n) (l : ℕ) :
    IntegrableOn (fun r => A.V r * A.u n l r ^ 2) (Ioi 0) := by
  convert Laguerre.integrable_exp
    (C (-2 * A.c * A.g) * X * A.quotientPoly n l ^ 2)
    (add_pos (A.decay hn) (A.decay hn)) using 1
  ext r
  rw [remove_r, V, neg_add, add_mul, exp_add]
  simp only [eval_mul, eval_C, eval_X, eval_pow]
  by_cases hr : r = 0
  · simp [hr]
  field_simp

private theorem virial_integral {n l : ℕ} (hn : l + 1 ≤ n) :
    (∫ r in Ioi 0, A.V r * A.u n l r ^ 2) =
      2 * A.E n * ∫ r in Ioi 0, A.u n l r ^ 2 := by
  have hn' : 0 < n := by omega
  let j := (l : ℝ) * (l + 1 : ℝ)
  let q := A.quotientPoly n l
  let p := A.poly n l
  let s := A.slope n l
  let w := C A.c * (X * s ^ 2 - p * s -
    (C j * X * q ^ 2 - C (2 * A.g) * p ^ 2 + C (A.d n ^ 2) * X * p ^ 2))
  have hw : (fun r => w.eval r * exp (-(A.d n + A.d n) * r)) =
      fun r => A.c * (r * deriv (A.u n l) r ^ 2 - A.u n l r * deriv (A.u n l) r -
        (j / r - 2 * A.g + A.d n ^ 2 * r) * A.u n l r ^ 2) := by
    ext r
    rw [du, neg_add, add_mul, exp_add, remove_r]
    simp only [w, s, p, q, eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X]
    have he : (A.poly n l).eval r = r * (A.quotientPoly n l).eval r := by
      simp [poly, quotientPoly, pow_succ]
      ring
    rw [he]
    by_cases hr : r = 0
    · simp [hr]
    field_simp
  have hi := (A.square_integrable hn' l).const_mul (2 * A.E n)
  have hv := A.potential_integrable hn' l
  have h := boundary w (by simp [w, p, poly]) (add_pos (A.decay hn') (A.decay hn'))
    (Integrable.sub hi hv)
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi hv, integral_const_mul] at h
  apply (sub_eq_zero.mp (h ?_)).symm
  intro r hr
  rw [hw]
  obtain ⟨f, f'⟩ := A.smooth n l r
  have i := hasDerivAt_id' r
  have t := (((hasDerivAt_const r j).fun_div i hr.ne').sub_const (2 * A.g)).add
    (i.const_mul (A.d n ^ 2))
  convert (((i.mul (f'.pow 2)).sub (f.mul f')).sub (t.mul (f.pow 2))).const_mul A.c using 1
  simp only [Pi.add_apply, Pi.pow_apply, A.equation hn hr, V, E, j]
  field_simp
  ring

/-- Expectations with the actual squared norm as denominator. -/
def expectation (n l : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ r in Ioi 0, f r * A.u n l r) / ∫ r in Ioi 0, A.u n l r ^ 2

/-- Coulomb virial theorem from the integrated dilation identity. -/
theorem virial {n l : ℕ} (hn : l + 1 ≤ n) :
    A.expectation n l (A.T l (A.u n l)) = -A.E n ∧
    A.expectation n l (fun r => A.V r * A.u n l r) = 2 * A.E n := by
  have hn' : 0 < n := by omega
  have hp := (A.norm_pos hn' l).ne'
  have hT : (∫ r in Ioi 0, A.T l (A.u n l) r * A.u n l r) =
      ∫ r in Ioi 0, A.E n * A.u n l r ^ 2 - A.V r * A.u n l r ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have h := A.eigenfunction hn hr
    unfold H at h
    linear_combination A.u n l r * h
  unfold expectation
  rw [hT, integral_sub ((A.square_integrable hn' l).const_mul _) (A.potential_integrable hn' l),
    integral_const_mul, A.virial_integral hn]
  constructor
  · field_simp
    ring
  · simp only [mul_assoc, ← sq]
    rw [A.virial_integral hn, mul_div_cancel_right₀ _ hp]

/-- All admissible shell energies are strictly negative. -/
theorem energy_negative {n : ℕ} (hn : 0 < n) : A.E n < 0 :=
  mul_neg_of_neg_of_pos (neg_lt_zero.mpr A.kinetic) (pow_pos (A.decay hn) _)

/-- The shell energies increase strictly with the principal quantum number. -/
theorem increasing {n m : ℕ} (hn : 0 < n) (hm : n < m) : A.E n < A.E m := by
  have hg : 0 < A.g := div_pos A.charge A.radius
  have hd : A.d m < A.d n :=
    div_lt_div_of_pos_left hg (by positivity) (by exact_mod_cast hm)
  exact mul_lt_mul_of_neg_left (sq_lt_sq' (by linarith [A.decay hn, A.decay (hn.trans hm)]) hd)
    (neg_lt_zero.mpr A.kinetic)

/-- Rydberg energy as a dimensional quantity. -/
def rydberg : Quantity Energy := ⟨A.Ry⟩

/-- Shell energy as a dimensional quantity. -/
def level (n : ℕ) : Quantity Energy := ⟨A.E n⟩

/-- Photon energy for emission from m to n. -/
def photon (n m : ℕ) : Quantity Energy := A.level m - A.level n

/-- Frequency from the transition energy and the positive Planck constant. -/
def frequency (p : PlanckConstant) (n m : ℕ) : Quantity Frequency :=
  ⟨(A.photon n m).value / p.h⟩

/-- Positive frequency for downward transitions. -/
theorem frequency_pos (p : PlanckConstant) {n m : ℕ} (hn : 0 < n) (hm : n < m) :
    0 < (A.frequency p n m).value :=
  div_pos (sub_pos.mpr (A.increasing hn hm)) p.h_pos

/-- Rydberg–Balmer energy difference with dimensions retained. Emission requires
`m > n ≥ 1` for upper level `m` and lower level `n`. Lean's `x / 0 = 0` convention makes
the identity total even when either index is zero. -/
theorem balmer (n m : ℕ) :
    A.photon n m = (A.Z ^ 2 * (1 / (n : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2)) • A.rydberg := by
  apply Quantity.value_injective
  change A.E m - A.E n = _ * A.Ry
  rw [bohr, bohr]
  ring

/-- Action times frequency has the dimension of energy. -/
theorem action_frequency : Action + Frequency = Energy := by dim_eq

/-- Planck relation for a shell transition. -/
theorem planck (p : PlanckConstant) (n m : ℕ) :
    A.photon n m = Quantity.cast action_frequency (planckQuantity p * A.frequency p n m) := by
  apply Quantity.value_injective
  change (A.photon n m).value = p.h * ((A.photon n m).value / p.h)
  exact (mul_div_cancel₀ _ p.h_pos.ne').symm

/-- The same transition relation holds for readings in every coherent unit system. -/
theorem balmer_in_units (s : UnitScale) (p : PlanckConstant) (n m : ℕ) :
    toUnits s (A.photon n m) =
      A.Z ^ 2 * (1 / (n : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) * toUnits s A.rydberg ∧
    toUnits s (A.photon n m) = toUnits s (planckQuantity p) * toUnits s (A.frequency p n m) := by
  constructor
  · rw [balmer, toUnits_smul]
  · rw [A.planck p, toUnits_cast, toUnits_mul]

open Chemlib.QuantumChemistry.Operators QuantumHamiltonianSystem

/-- Eigenstates realizing the shell energies reproduce the hydrogen photon energy. -/
theorem spectral_photon {Q H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [QuantumHamiltonianSystem Q H] (q : Q)
    (x y : (op q).domain) (hx : x.val ≠ 0) (hy : y.val ≠ 0) (n m : ℕ)
    (ha : (op q).op x = (A.E n : ℂ) • x.val) (hb : (op q).op y = (A.E m : ℂ) • y.val) :
    transitionEnergy q x y = A.photon n m :=
  transitionEnergy_of_eigen q x y hx hy ha hb

end Atom

/-- Magnetic multiplicities in shell n. -/
theorem shell (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Spin one-half doubles the shell dimension. -/
theorem shell_spin (n : ℕ) : ∑ l ∈ Finset.range n, 2 * (2 * l + 1) = 2 * n ^ 2 := by
  rw [← Finset.mul_sum, shell]

set_option linter.hashCommand false in
#lint only docBlame

end Chemlib.QuantumChemistry.Hydrogen

noncomputable section

namespace Chemlib.QuantumChemistry.Operators

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.Premises
open scoped InnerProductSpace
open QuantumHamiltonianSystem

namespace Diagonal

/-- One coordinate per principal shell, without multiplicities or continuum states. -/
def shellLevels (A : Hydrogen.Atom) (k : ℕ) : ℝ := A.E (k + 1)

/-- The first physical shell minimizes the discrete spectrum. -/
theorem firstShell (A : Hydrogen.Atom) (k : ℕ) : shellLevels A 0 ≤ shellLevels A k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (A.increasing (n := 1) (m := k + 2) one_pos (by omega)).le

/-- The hydrogenic bound-state energies realized on the shell index space. -/
def shellSystem (A : Hydrogen.Atom) : SemiboundedObservable Space where
  observable := observable (shellLevels A)
  bound := A.E 1
  bounded := lower_bound (firstShell A)

/-- The ground energy of the shell model is the first hydrogen level. -/
@[chemlib_simp] theorem shellGround (A : Hydrogen.Atom) :
    (⟨energyLowerBound (shellSystem A)⟩ : Quantity Energy) = A.level 1 :=
  Quantity.ext (groundEnergyInf_eq 0 (firstShell A))

/-- The diagonal generator realizes the discrete hydrogenic system. -/
theorem shellGenerator (A : Hydrogen.Atom) :
    (generator (shellLevels A)).ham = op (shellSystem A) := rfl

end Diagonal

instance : QuantumHamiltonianSystem Hydrogen.Atom Diagonal.Space :=
  realizeSystem Diagonal.shellSystem

/-- Shell zero in the diagonal basis corresponds to principal number one. -/
theorem hydrogenGround (a : Hydrogen.Atom) : energyLowerBound a = a.E 1 :=
  Diagonal.groundEnergyInf_eq 0 (Diagonal.firstShell a)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Q : Type*} [QuantumHamiltonianSystem Q H] (q : Q) (x y : (op q).domain)

variable (A : Hydrogen.Atom) (n m : ℕ) (hx : x.val ≠ 0) (hy : y.val ≠ 0)
  (hn : (op q).op x = (A.E n : ℂ) • x.val) (hm : (op q).op y = (A.E m : ℂ) • y.val)

include hx hy hn hm in
/-- A realization of two hydrogen levels gives the oriented photon energy. -/
theorem hydrogenGap : transitionEnergy q x y = (A.photon n m : Quantity Energy) :=
  transitionEnergy_of_eigen q x y hx hy hn hm

include hx hy hn hm in
/-- The same realization identifies the Balmer frequency without any unit convention. -/
theorem hydrogenFrequency (p : PlanckConstant) :
    bohrFrequency q x y p = (A.frequency p n m : Quantity Frequency) := by
  rw [bohrFrequency, hydrogenGap q x y A n m hx hy hn hm]
  rfl

/-- Every pair of positive principal levels gives a witnessed line in the shell model. -/
theorem shellTransition (atom : Hydrogen.Atom) (i j : ℕ) (p : PlanckConstant) :
    ∃ v w : (op (Diagonal.shellSystem atom)).domain, ‖v.val‖ = 1 ∧ ‖w.val‖ = 1 ∧
      bohrFrequency (Diagonal.shellSystem atom) v w p =
        (atom.frequency p (i + 1) (j + 1) : Quantity Frequency) := by
  obtain ⟨v, hv, ev⟩ := Diagonal.level (Diagonal.shellLevels atom) i
  obtain ⟨w, hw, ew⟩ := Diagonal.level (Diagonal.shellLevels atom) j
  exact ⟨v, w, hv, hw, hydrogenFrequency (Diagonal.shellSystem atom) v w atom (i + 1) (j + 1)
    (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)) ev ew p⟩

end Chemlib.QuantumChemistry.Operators

end
