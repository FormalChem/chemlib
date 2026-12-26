/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module
public import Chemlib.Foundations.ChemicalSystemClass
public import Chemlib.Meta.MaxwellTactics
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.DimEq
public import Chemlib.Thermodynamics.OpenThermodynamics
public import Mathlib.Analysis.Calculus.Deriv.Mul
/-!
# Gibbs–Duhem relation

## ModelAssumptions

- **Premise structure**: `ExtensiveOn` (3 local fields — `isOpen`, `smul_mem`, `map_smul`; no
  parent).
- **Physical idealizations**: Internal energy is homogeneous of degree one under joint scaling of
  extensive variables.
- **Validity regime**: The open domain is stable under all positive dimensionless scale factors.
  Derivative identities require the stated regularity.
- **Failure modes**: A quadratic energy scales with the square of the factor and can violate the
  degree-one Euler identity.
- **Regime-independent results**: Differentiation along a ray pairs the differential with its
  direction without assuming extensivity.
-/
@[expose] public section
namespace Chemlib.Thermodynamics.GibbsDuhem

open Set Filter
open scoped Topology BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extensive potential scales linearly on every positive ray of its open domain. -/
structure ExtensiveOn (U : E → ℝ) (D : Set E) : Prop where
  isOpen : IsOpen D
  smul_mem : ∀ x ∈ D, ∀ a : ℝ, 0 < a → a • x ∈ D
  map_smul : ∀ x ∈ D, ∀ a : ℝ, 0 < a → U (a • x) = a * U x

/-- Differentiate the positive ray through `x` at scale one. This includes arbitrary
finite-dimensional real state spaces and does not require a basis. -/
theorem euler_homogeneous_one {U : E → ℝ} {D : Set E} (h : ExtensiveOn U D)
    (hU : DifferentiableOn ℝ U D) {x : E} (hx : x ∈ D) :
    U x = fderiv ℝ U x x := by
  have hscale : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hchain := ((hU x hx).differentiableAt (h.isOpen.mem_nhds hx)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 1 hscale (one_smul ℝ x).symm
  have heq : (fun a : ℝ => a * U x) =ᶠ[𝓝 1] U ∘ (fun a : ℝ => a • x) :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun a ha => (h.map_smul x hx a ha).symm
  simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (U x)).unique
    (hchain.congr_of_eventuallyEq heq)

variable {ι : Type*} [Fintype ι]

/-- Coordinates of an extensive state `(S, V, n)` or its intensive variables `(T, p, μ)`. -/
abbrev State (ι : Type*) := ℝ × ℝ × (ι → ℝ)

/-- Bilinear Gibbs–Duhem pairing. Fixing the extensive state gives a continuous linear
residual on the intensive increments, suitable for a row of a phase-equilibrium derivative. -/
def intensiveResidual : State ι →L[ℝ] State ι →L[ℝ] ℝ :=
  let s := ContinuousLinearMap.fst ℝ ℝ (ℝ × (ι → ℝ))
  let rest := ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ))
  let v := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp rest
  let n := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp rest
  s.smulRight s - v.smulRight v +
    ∑ i : ι, let ni := (ContinuousLinearMap.proj i).comp n
             ni.smulRight ni

@[simp] theorem intensiveResidual_apply (z q : State ι) :
    intensiveResidual z q = z.1 * q.1 - z.2.1 * q.2.1 + ∑ i, z.2.2 i * q.2.2 i := by
  simp [intensiveResidual]

variable [DecidableEq ι]

/-- The three entries are the entropy partial, minus the volume partial, and the species
partials of the internal energy. -/
def intensiveVariables (U : State ι → ℝ) (x : State ι) : State ι :=
  let A := fderiv ℝ U x
  (A (1, 0, 0), -A (0, 1, 0), fun i => A (0, 0, Pi.single i 1))

private theorem speciesExpansion (A : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    A v = ∑ i, A (Pi.single i 1) * v i := by
  calc
    A v = A (∑ i, (v i) • Pi.single i (1 : ℝ)) := by
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    _ = _ := by simp [map_sum, mul_comm]

/-- Coordinate form of the fundamental differential `dU = T dS - p dV + ∑ μᵢ dnᵢ`. -/
theorem internalEnergy_fderiv_apply (U : State ι → ℝ) (x v : State ι) :
    fderiv ℝ U x v = intensiveResidual (intensiveVariables U x) v := by
  let A := fderiv ℝ U x
  let inj : (ι → ℝ) →L[ℝ] State ι := (ContinuousLinearMap.inr ℝ ℝ _).comp
    (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))
  have h : v = v.1 • ((1, 0, 0) : State ι) + v.2.1 • ((0, 1, 0) : State ι) + inj v.2.2 := by
    ext <;> simp [inj]
  change A v = _
  rw [h, map_add, map_add, map_smul, map_smul, ← ContinuousLinearMap.comp_apply A inj,
    speciesExpansion (A.comp inj)]
  simp [intensiveVariables, A, inj, mul_comm]

/-- Euler's internal-energy identity with temperature, pressure and chemical potentials
computed from the Fréchet derivative in extensive coordinates. -/
theorem euler_internalEnergy {U : State ι → ℝ} {D : Set (State ι)} (h : ExtensiveOn U D)
    (hU : DifferentiableOn ℝ U D) {x : State ι} (hx : x ∈ D) :
    U x = (intensiveVariables U x).1 * x.1 - (intensiveVariables U x).2.1 * x.2.1 +
      ∑ i, (intensiveVariables U x).2.2 i * x.2.2 i :=
  (euler_homogeneous_one h hU hx).trans (internalEnergy_fderiv_apply U x x |>.trans
    (intensiveResidual_apply _ _))

/-- Differentiate Euler's identity along a state path, then cancel the fundamental
differential. Only the derivative of the intensive variables along this path is needed. -/
theorem gibbsDuhem_intensiveResidual {U : State ι → ℝ} {D : Set (State ι)}
    (h : ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : ℝ → State ι} {t : ℝ} {v dq : State ι} (ht : x t ∈ D)
    (hx : HasDerivAt x v t) (hq : HasDerivAt (intensiveVariables U ∘ x) dq t) :
    intensiveResidual (x t) dq = 0 := by
  have hlocal : ∀ᶠ s in 𝓝 t, x s ∈ D := hx.continuousAt (h.isOpen.mem_nhds ht)
  let q := intensiveVariables U ∘ x
  have hEuler : U ∘ x =ᶠ[𝓝 t] fun s => intensiveResidual (q s) (x s) :=
    hlocal.mono fun s hs => (euler_homogeneous_one h hU hs).trans
      (internalEnergy_fderiv_apply U (x s) (x s))
  have hform : HasDerivAt (fun s => intensiveResidual (q s)) (intensiveResidual dq) t :=
    (intensiveResidual (ι := ι)).hasFDerivAt.comp_hasDerivAt t hq
  have hprod : HasDerivAt (U ∘ x) (intensiveResidual dq (x t) + intensiveResidual (q t) v) t :=
    (hform.clm_apply hx).congr_of_eventuallyEq hEuler
  have hpath := ((hU _ ht).differentiableAt (h.isOpen.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t hx
  have heq := hpath.unique hprod
  rw [internalEnergy_fderiv_apply] at heq
  change intensiveResidual (q t) v = intensiveResidual dq (x t) + intensiveResidual (q t) v at heq
  have hz : intensiveResidual dq (x t) = 0 := by simpa using heq.symm
  simpa only [intensiveResidual_apply, mul_comm] using hz

/-- Along any differentiable state path with differentiable intensive variables,
`S dT - V dp + ∑ nᵢ dμᵢ = 0`. -/
theorem gibbsDuhem_differential {U : State ι → ℝ} {D : Set (State ι)}
    (h : ExtensiveOn U D) (hU : DifferentiableOn ℝ U D)
    {x : ℝ → State ι} {t : ℝ} {v dq : State ι} (ht : x t ∈ D)
    (hx : HasDerivAt x v t) (hq : HasDerivAt (intensiveVariables U ∘ x) dq t) :
    (x t).1 * dq.1 - (x t).2.1 * dq.2.1 + ∑ i, (x t).2.2 i * dq.2.2 i = 0 := by
  simpa only [intensiveResidual_apply] using gibbsDuhem_intensiveResidual h hU ht hx hq

section FreeEnergy

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R] [DecidableEq X]
variable {N : OpenStoichiometry X Y R} {K : PositiveKinetics X R}

/-- At fixed temperature, volume and reservoir potentials, `Φ` is a function of internal
composition alone. For amounts in moles, take `Φ = F / (RT)`: its composition partials
are the dimensionless molar chemical potentials `μᵢ / (RT)`, in the units of the log ratio
in `L.balance`. The identification of each partial with `L.muX` is an explicit input. -/
theorem freeEnergy_hasFDerivAt (L : LocalDetailedBalance N K) (Φ : (X → ℝ) → ℝ)
    (hΦ : ∀ x ∈ K.domain, DifferentiableAt ℝ Φ x)
    (hμ : ∀ x ∈ K.domain, ∀ i, fderiv ℝ Φ x (Pi.single i 1) = L.muX x i)
    {x : X → ℝ} (hx : x ∈ K.domain) :
    HasFDerivAt Φ (potentialDifferential (L.muX x)) x := by
  have heq : fderiv ℝ Φ x = potentialDifferential (L.muX x) := by
    ext v
    rw [speciesExpansion, potentialDifferential_apply]
    simp only [hμ x hx]
  exact heq ▸ (hΦ x hx).hasFDerivAt

/-- The fixed-temperature, fixed-volume free energy with the given reservoir potentials
supplies the gradient field required by the open-system free-energy balance. -/
def freeEnergyPotential (L : LocalDetailedBalance N K) (Φ : (X → ℝ) → ℝ)
    (hΦ : ∀ x ∈ K.domain, DifferentiableAt ℝ Φ x)
    (hμ : ∀ x ∈ K.domain, ∀ i, fderiv ℝ Φ x (Pi.single i 1) = L.muX x i) :
    FreeEnergyPotential L where
  energy := Φ
  gradient _ hx := (freeEnergy_hasFDerivAt L Φ hΦ hμ hx).hasFDerivWithinAt

end FreeEnergy

theorem extensiveOn_witness :
    ExtensiveOn (fun x : State Unit => x.1 - x.2.1 + 2 * x.2.2 ())
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ()} := by
  constructor
  · have hs : Continuous (fun x : State Unit => x.1) := continuous_fst
    have hv : Continuous (fun x : State Unit => x.2.1) := continuous_snd.fst
    have hn : Continuous (fun x : State Unit => x.2.2 ()) :=
      (continuous_apply ()).comp continuous_snd.snd
    have h0 : Continuous (fun _ : State Unit => (0 : ℝ)) := continuous_const
    exact (isOpen_lt h0 hs).inter ((isOpen_lt h0 hv).inter (isOpen_lt h0 hn))
  · rintro x ⟨hs, hv, hn⟩ a ha
    exact ⟨mul_pos ha hs, mul_pos ha hv, mul_pos ha hn⟩
  · intro x _ a _
    change a * x.1 - a * x.2.1 + 2 * (a * x.2.2 ()) = _
    ring

end
noncomputable section

open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems
open Chemlib.Foundations.Premises

variable (s : Quantity Entropy) (v : Quantity Volume) (n : Quantity (base .amount))
  (dt : PositiveTemperature) (dp : Quantity Pressure) (dμ : Quantity MolarEnergy)

/-- Single-component Gibbs–Duhem residual for a positive temperature increment. -/
def pureResidual : Quantity Energy :=
  Quantity.cast (by dim_eq) (s * temperatureQuantity dt) -
    Quantity.cast (by dim_eq) (v * dp) + Quantity.cast (by dim_eq) (n * dμ)

/-- The typed energy residual agrees with the single-component differential pairing. -/
theorem pureResidual_si (_hs : 0 < s.value) (_hv : 0 < v.value) (_hn : 0 < n.value) :
    (pureResidual s v n dt dp dμ).value =
      intensiveResidual (ι := Unit) (s.value, v.value, fun _ => n.value)
        (dt.T, dp.value, fun _ => dμ.value) := by
  rw [intensiveResidual_apply, Fintype.sum_unique]
  rfl

/-- At zero residual the pressure and temperature terms determine the chemical increment. -/
theorem pureResidual_solve (_hs : 0 < s.value) (_hv : 0 < v.value) (hn : 0 < n.value)
    (h : pureResidual s v n dt dp dμ = 0) :
    dμ.value = (v.value * dp.value - s.value * dt.T) / n.value := by
  have he := congrArg Quantity.value h
  change s.value * dt.T - v.value * dp.value + n.value * dμ.value = 0 at he
  apply (eq_div_iff hn.ne').mpr
  rw [mul_comm, ← neg_sub]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

end

end Chemlib.Thermodynamics.GibbsDuhem

namespace Chemlib.Thermodynamics.GibbsDuhem

open Chemlib.Foundations ChemicalMixture

/-- At fixed temperature and pressure the mixture derivative annihilates the residual. -/
theorem mixture_residual {M S : Type*} [Fintype S] [ChemicalMixture M S]
    (x : ℝ → M) (t s v : ℝ) (dn dμ : S → ℝ)
    (hn : ∀ i, HasDerivAt (fun u => moles (x u) i) (dn i) t)
    (hμ : ∀ i, HasDerivAt (fun u => chemPot (x u) i) (dμ i) t)
    (hg : HasDerivAt (fun u => totalGibbs (x u)) (∑ i, dn i * chemPot (x t) i) t) :
    intensiveResidual (s, v, moles (x t)) (0, 0, dμ) = 0 := by
  rw [intensiveResidual_apply]
  simp only [mul_zero, sub_zero, zero_add]
  exact ChemicalMixture.gibbs_duhem x t dn dμ hn hμ hg

open Chemlib.Meta.MaxwellTactics

variable {G S V μ : Potential} {t p n : ℝ}

/-- For extensive entropy, the temperature coefficient of the pure residual vanishes. -/
theorem thermal_residual (c : Gibbs G S V μ) (h : MixedPartials (xAmount G) t n p)
    (hs : S t p n = n * dN S t p n) : S t p n + n * dX μ t p n = 0 := by
  rw [hs]
  chemlib_maxwell

/-- For extensive volume, the pressure coefficient vanishes as well. -/
theorem mechanical_residual (c : Gibbs G S V μ) (h : MixedPartials (yAmount G) p n t)
    (hv : V t p n = n * dN V t p n) : n * dY μ t p n - V t p n = 0 := by
  rw [hv]
  chemlib_maxwell

end Chemlib.Thermodynamics.GibbsDuhem
