/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.NativeRotationSectorDefs
import Bolza.T3NativeQuarter
import Bolza.SpectralTrace.WitnessSpectralTransport

/-! Covariance under the literal native actions passes through scalar H¹
transport on the glued curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.WitnessRotationSector

open GluedCurve MeasureTheory
open GeneratorTransport NativeTraceCovariance
open NativeQuarterCovariance (framePerm frameSign)
open NativeRotationSector (RhoCovariant rhoSector)
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (nativeVolume)
open KYBall
open scoped UpperHalfPlane

variable (G G' : Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint) (B : ThinPartAmbientL2.Cover G'.group G'.disjoint)

private theorem transfer_law {f g f' g' : Space → ℝ} {k : Space → Space} {c : ℝ}
    (hk : MeasurePreserving k (nativeVolume G') (nativeVolume G'))
    (hf : f' =ᵐ[nativeVolume G'] f) (hg : g' =ᵐ[nativeVolume G'] g)
    (hlaw : (fun x => f (k x)) =ᵐ[nativeVolume G] fun x => c * g x) :
    (fun x => f' (k x)) =ᵐ[nativeVolume G'] fun x => c * g' x := by
  have hm := WitnessSpectralTransport.native_volume_eq G G'
  have hlaw' : (fun x => f (k x)) =ᵐ[nativeVolume G'] fun x => c * g x := hm ▸ hlaw
  filter_upwards [hk.quasiMeasurePreserving.ae hf, hg, hlaw'] with x hxf hxg hx
  exact hxf.trans (hx.trans (congrArg (c * ·) hxg.symm))

set_option maxHeartbeats 1000000 in
/-- Scalar values on the common volume carry the three generator laws and the quarter-turn law. -/
theorem covariant (E : Reference.H1 G A →ₗ[ℝ] Reference.H1 G' B)
    (hvalue : ∀ u, (fun x => Reference.value G' B (E u) x) =ᵐ[nativeVolume G']
      fun x => Reference.value G A u x)
    (T : Fin 3 → Reference.H1 G A) (hT : RhoCovariant G A T) :
    RhoCovariant G' B (fun i => E (T i)) := by
  obtain ⟨hgen, hquarter⟩ := (NativeRotationSector.rhoCovariant_iff G A T).mp hT
  apply (NativeRotationSector.rhoCovariant_iff G' B _).mpr
  refine ⟨fun g i => ?_, fun i => ?_⟩
  · exact transfer_law G G' (T3NativeTrialLaws.generator_measurePreserving G' g)
      (hvalue (T i)) (hvalue (T (axes g i))) (hgen g i)
  · exact transfer_law G G' (T3NativeQuarter.quarter_measurePreserving G')
      (hvalue (T i)) (hvalue (T (framePerm i))) (hquarter i)

/-- The linear span of all native covariant triples transports within the same rotation sector. -/
theorem sector (E : Reference.H1 G A →ₗ[ℝ] Reference.H1 G' B)
    (hvalue : ∀ u, (fun x => Reference.value G' B (E u) x) =ᵐ[nativeVolume G']
      fun x => Reference.value G A u x) :
    (rhoSector G A).map E ≤ rhoSector G' B := by
  apply Submodule.map_le_iff_le_comap.mpr
  rw [NativeRotationSector.rhoSector_eq G A]
  apply Submodule.span_le.mpr
  rintro _ ⟨T, hT, i, rfl⟩
  exact NativeRotationSector.mem_of_covariant G' B _
    (covariant G G' A B E hvalue T hT) i

#print axioms covariant
#print axioms sector

end Bolza.SpectralTrace.WitnessRotationSector
