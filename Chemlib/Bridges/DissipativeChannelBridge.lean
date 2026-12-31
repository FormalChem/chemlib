/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Foundations.DissipativeChannel
public import Chemlib.Foundations.LinearTransportClass
public import Chemlib.Electrochemistry.ButlerVolmer
public import Chemlib.ChemicalEngineering.FickDiffusion
public import Chemlib.Thermodynamics.DeDonderAffinity

/-!
# Bridges from domain flux laws to dissipative channels

## Physical Scope

The bridges reuse constitutive laws already present in electrochemistry, diffusion,
linear transport, and reversible reaction thermodynamics.  Positivity conclusions
come from the channel abstractions under the stated physical hypotheses.
-/

@[expose] public section

namespace Chemlib.Bridges.DissipativeChannelBridge

open Chemlib.Foundations
open Chemlib.Electrochemistry
open Chemlib.ChemicalEngineering.FickDiffusion
open Chemlib.Thermodynamics.DeDonderAffinity

noncomputable section

/-- The Butler--Volmer current is a monotone dissipative channel. -/
def butlerVolmerChannel (i0 alpha f : ℝ) (hi : 0 < i0) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hf : 0 < f) : MonotoneChannel :=
  { flux := bvCurrent i0 alpha f
    flux_zero := bvCurrent_zero i0 alpha f
    strictMono := bvCurrent_strictMono hi ha ha1 hf }

theorem butlerVolmer_dissipation_nonneg (i0 alpha f eta : ℝ)
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) :
    0 ≤ eta * bvCurrent i0 alpha f eta := by
  have h := MonotoneChannel.dissipation_nonneg
    (butlerVolmerChannel i0 alpha f hi ha ha1 hf) eta
  simpa [MonotoneChannel.dissipation, butlerVolmerChannel, mul_comm] using h

theorem butlerVolmer_dissipation_eq_zero_iff (i0 alpha f eta : ℝ)
    (hi : 0 < i0) (ha : 0 < alpha) (ha1 : alpha < 1) (hf : 0 < f) :
    eta * bvCurrent i0 alpha f eta = 0 ↔ eta = 0 := by
  have h := MonotoneChannel.dissipation_eq_zero_iff
    (butlerVolmerChannel i0 alpha f hi ha ha1 hf) eta
  simpa [MonotoneChannel.dissipation, butlerVolmerChannel, mul_comm] using h

/-- A positive linear-transport law is an instance of `MonotoneChannel`. -/
def linearTransportChannel {M : Type*} [LinearTransportLaw M] (m : M)
    (hm : 0 < LinearTransportLaw.L m) : MonotoneChannel :=
  { flux := LinearTransportLaw.J m
    flux_zero := LinearTransportLaw.flux_zero m
    strictMono := LinearTransportLaw.strictMono_of_pos m hm }

theorem linearTransport_dissipation_nonneg {M : Type*} [LinearTransportLaw M]
    (m : M) (x : ℝ) (hm : 0 < LinearTransportLaw.L m) :
    0 ≤ x * LinearTransportLaw.J m x := by
  have h := MonotoneChannel.dissipation_nonneg (linearTransportChannel m hm) x
  simpa [MonotoneChannel.dissipation, linearTransportChannel, mul_comm] using h

theorem linearTransport_dissipation_eq_zero_iff {M : Type*} [LinearTransportLaw M]
    (m : M) (x : ℝ) (hm : 0 < LinearTransportLaw.L m) :
    x * LinearTransportLaw.J m x = 0 ↔ x = 0 := by
  have h := MonotoneChannel.dissipation_eq_zero_iff (linearTransportChannel m hm) x
  simpa [MonotoneChannel.dissipation, linearTransportChannel, mul_comm] using h

/-- Fick's slab flux paired with its concentration gradient is dissipative. -/
theorem fick_slab_dissipation_nonneg (D L d : ℝ) (hD : 0 < D) (hL : 0 < L) :
    0 ≤ (d / L) * slabFlux D L d := by
  have h := MonotoneChannel.dissipation_nonneg (LinearChannel D hD) (d / L)
  rw [slabFlux_eval D L d]
  convert h using 1
  simp [MonotoneChannel.dissipation, LinearChannel]
  field_simp [hL.ne']

theorem fick_slab_dissipation_eq_zero_iff (D L d : ℝ) (hD : 0 < D) (hL : 0 < L) :
    (d / L) * slabFlux D L d = 0 ↔ d = 0 := by
  have h := MonotoneChannel.dissipation_eq_zero_iff (LinearChannel D hD) (d / L)
  have heq : (LinearChannel D hD).dissipation (d / L) =
      (d / L) * slabFlux D L d := by
    simp [MonotoneChannel.dissipation, LinearChannel, slabFlux_eval]
    field_simp [hL.ne']
  rw [← heq]
  constructor
  · intro hz
    have hz' := h.mp hz
    exact (div_eq_zero_iff.mp hz').resolve_right hL.ne'
  · intro hd
    apply h.mpr
    simp [hd]

/-- A channel affinity is the domain affinity of a one-channel stoichiometry. -/
theorem deDonderChannel_affinity_eq_domain (C : DeDonderChannel) :
    C.affinity = Chemlib.Thermodynamics.DeDonderAffinity.affinity (fun _ : Fin 1 => (-1 : ℝ))
      (fun _ => C.affinity) := by
  simp [DeDonderChannel.affinity, Chemlib.Thermodynamics.DeDonderAffinity.affinity]

/-- Channel entropy rate is the domain network-production definition. -/
theorem deDonderChannel_entropyRate_eq_networkProduction (C : DeDonderChannel) :
    C.entropyRate = Chemlib.Thermodynamics.DeDonderAffinity.networkProduction
      (fun _ : Fin 1 => C.affinity) (fun _ => C.netFlux) C.T := by
  simp [DeDonderChannel.entropyRate, DeDonderChannel.netFlux,
    Chemlib.Thermodynamics.DeDonderAffinity.networkProduction, dotProduct]
  ring

/-- Channel dissipation is temperature times domain network production. -/
theorem deDonderChannel_dissipation_eq_networkProduction (C : DeDonderChannel) :
    C.dissipation = C.T * Chemlib.Thermodynamics.DeDonderAffinity.networkProduction
      (fun _ : Fin 1 => C.affinity) (fun _ => C.netFlux) C.T := by
  rw [← deDonderChannel_entropyRate_eq_networkProduction C]
  change (C.rf - C.rb) * C.affinity = C.T *
    ((C.rf - C.rb) * C.affinity / C.T)
  field_simp [C.hT.ne']

/-- Channel entropy rate is the mass-action production from De Donder affinity. -/
theorem deDonderChannel_entropyRate_eq_mass_action_production (C : DeDonderChannel) :
    C.entropyRate = C.R * ((C.rf - C.rb) * Real.log (C.rf / C.rb)) := by
  have h := (Chemlib.Thermodynamics.DeDonderAffinity.mass_action_production
    (A := C.affinity) (R := C.R) (T := C.T) (f := C.rf) (b := C.rb)
    C.hR C.hT C.hrf C.hrb rfl).1
  simpa [DeDonderChannel.entropyRate, DeDonderChannel.dissipation,
    DeDonderChannel.netFlux, mul_comm, mul_left_comm, mul_assoc] using h

/-- Positive channel dissipation follows from the reversible channel theorem. -/
theorem deDonderAffinity_channel_nonneg {rf rb R T : ℝ}
    (hrf : 0 < rf) (hrb : 0 < rb) (hR : 0 < R) (hT : 0 < T) :
    0 ≤ (DeDonderChannel.mk rf rb R T hrf hrb hR hT).dissipation := by
  let C : DeDonderChannel := DeDonderChannel.mk rf rb R T hrf hrb hR hT
  exact C.deDonder_dissipation_nonneg

/-- Channel dissipation vanishes exactly at equal one-way rates. -/
theorem deDonderAffinity_channel_eq_zero_iff {rf rb R T : ℝ}
    (hrf : 0 < rf) (hrb : 0 < rb) (hR : 0 < R) (hT : 0 < T) :
    (DeDonderChannel.mk rf rb R T hrf hrb hR hT).dissipation = 0 ↔ rf = rb := by
  let C : DeDonderChannel := DeDonderChannel.mk rf rb R T hrf hrb hR hT
  exact C.deDonder_dissipation_eq_zero_iff

end
end Chemlib.Bridges.DissipativeChannelBridge
