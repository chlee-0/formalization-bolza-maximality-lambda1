/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeUpperPair
import Bolza.KYBall.NativeChartValue

/-! Globalize the local gradient comparison on the hyperbolic cover. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeUpperPairGlobal

open Bundle GluedCurve MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenRegularityCoordinates (Plane coordinates height upper coordinateLift)
open SpectralTrace.EigenTransportCoordinates (planePoint planePoint_leftInverse)
open SpectralTrace.EigenTransportChart (exists_patch sheet_subset_upper)
open SpectralTrace.EigenTransportArea (planeArea planePoint_measurePreserving)
open SpectralTrace.EigenGradientChart (liftPoint)
open Gap.GroundStateWeak (pairing)

/-- Compare the weak pairing with the classical hyperbolic energy
density of the representatives. All sheet choices disappear
from the resulting equality on the literal hyperbolic cover. -/
theorem pairing_ae (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) (f t : Space → ℝ)
    (hu : (fun x => Reference.value G A u x) =ᵐ[BolzaSpectralInput.nativeVolume G] f)
    (hv : (fun x => Reference.value G A v x) =ᵐ[BolzaSpectralInput.nativeVolume G] t)
    (hf : ContDiffOn ℝ 1 (f ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet)
    (ht : ContDiffOn ℝ 1 (t ∘ G.projection ∘ UpperHalfPlane.ofComplex)
      UpperHalfPlane.upperHalfPlaneSet) :
    (fun w : ℍ => pairing G A u v (G.projection w)) =ᵐ[volume]
      fun w => w.im ^ 2 * EuclideanRadialPair.pairing
        (f ∘ G.projection ∘ UpperHalfPlane.ofComplex)
        (t ∘ G.projection ∘ UpperHalfPlane.ofComplex) (w : ℂ) := by
  let F : ℂ → ℝ := f ∘ G.projection ∘ UpperHalfPlane.ofComplex
  let T : ℂ → ℝ := t ∘ G.projection ∘ UpperHalfPlane.ofComplex
  let P : Plane → Prop := fun p =>
    pairing G A u v (liftPoint G p) =
      height p ^ 2 * EuclideanRadialPair.pairing F T (coordinates.symm p)
  choose z U hU hc hs using (fun p : upper => exists_patch G p p.property)
  have hcover : (⋃ p : upper, (U p : Set Plane)) = upper := by
    apply le_antisymm
    · exact iUnion_subset fun p => subset_closure.trans ((hs p).trans (sheet_subset_upper G (z p)))
    · exact fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hU ⟨p, hp⟩⟩
  obtain ⟨S, hS, he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p => (U p : Set Plane)) (fun p => (U p).isOpen)
  letI : Countable S := hS.to_subtype
  have hcount : (⋃ p : S, (U p.1 : Set Plane)) = upper := by
    rw [iUnion_subtype, he, hcover]
  have hlocal (p : S) : ∀ᵐ x ∂volume.restrict (U p.1 : Set Plane), P x :=
    NativeUpperPair.pairing_ae G A u v (z p.1) (U p.1) (hc p.1) (hs p.1) F T hf ht
      (NativeChartValue.lift_ae G hu (U p.1) (hc p.1)
        ((hs p.1).trans (sheet_subset_upper G (z p.1))))
      (NativeChartValue.lift_ae G hv (U p.1) (hc p.1)
        ((hs p.1).trans (sheet_subset_upper G (z p.1))))
  have hflat : ∀ᵐ x ∂volume.restrict upper, P x := by
    have hpieces : ∀ᵐ x ∂(volume : Measure Plane), ∀ p : S, x ∈ (U p.1 : Set Plane) → P x :=
      ae_all_iff.mpr fun p => (ae_restrict_iff' (U p.1).isOpen.measurableSet).mp (hlocal p)
    have hopen : IsOpen (⋃ p : S, (U p.1 : Set Plane)) :=
      isOpen_iUnion fun p => (U p.1).isOpen
    rw [← hcount, ae_restrict_iff' hopen.measurableSet]
    filter_upwards [hpieces] with x hx hmem
    obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
    exact hx p hp
  have hweighted : ∀ᵐ x ∂planeArea, P x :=
    (withDensity_absolutelyContinuous _ _).ae_le hflat
  filter_upwards [planePoint_measurePreserving.quasiMeasurePreserving.ae hweighted] with w hw
  have hx : coordinates.symm (planePoint w) = (w : ℂ) :=
    coordinates.symm_apply_apply (w : ℂ)
  simpa only [P, liftPoint, height, hx, UpperHalfPlane.ofComplex_apply,
    UpperHalfPlane.coe_im, F, T] using hw

end Bolza.KYBall.NativeUpperPairGlobal

#print axioms Bolza.KYBall.NativeUpperPairGlobal.pairing_ae
