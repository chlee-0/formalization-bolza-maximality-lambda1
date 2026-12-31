/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeChartPair
import Bolza.KYBall.NativeChartGradient
import Bolza.KYBall.EuclideanRadialPair

/-! Identification of the native mixed pairing with the classical
Dirichlet density for C¹ representatives. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeUpperPair

open Bundle GluedCurve MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenRegularityCoordinates (Plane coordinates height upper coordinateLift)
open SpectralTrace.EigenTransportChart (sheet sheet_subset_upper)
open SpectralTrace.EigenGradientChart (density liftPoint)
open SpectralTrace.EigenGradientField (planarGradient)
open Gap.GroundStateWeak (pairing)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

private theorem pairing_of_differentials {F T : ℂ → ℝ} {p : Plane} {a b : Plane}
    (hF : DifferentiableAt ℝ F (coordinates.symm p))
    (hT : DifferentiableAt ℝ T (coordinates.symm p))
    (ha : innerSL ℝ a = fderiv ℝ (F ∘ coordinates.symm) p)
    (hb : innerSL ℝ b = fderiv ℝ (T ∘ coordinates.symm) p) :
    EuclideanRadialPair.pairing F T (coordinates.symm p) = inner ℝ a b := by
  have hco : HasFDerivAt (coordinates.symm : Plane → ℂ)
      coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap p :=
    coordinates.symm.toContinuousLinearEquiv.hasFDerivAt
  have hA := (hF.hasFDerivAt.comp p hco).fderiv
  have hB := (hT.hasFDerivAt.comp p hco).fderiv
  have hderF (u : ℂ) : fderiv ℝ F (coordinates.symm p) u =
      inner ℝ (coordinates.symm a) u := by
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinates u)) (ha.trans hA)
    change inner ℝ a (coordinates u) =
      fderiv ℝ F (coordinates.symm p) (coordinates.symm (coordinates u)) at h
    rw [coordinates.symm_apply_apply] at h
    exact h.symm.trans (by
      simpa only [coordinates.symm_apply_apply] using
        (coordinates.symm.inner_map_map a (coordinates u)).symm)
  have hderT (u : ℂ) : fderiv ℝ T (coordinates.symm p) u =
      inner ℝ (coordinates.symm b) u := by
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (coordinates u)) (hb.trans hB)
    change inner ℝ b (coordinates u) =
      fderiv ℝ T (coordinates.symm p) (coordinates.symm (coordinates u)) at h
    rw [coordinates.symm_apply_apply] at h
    exact h.symm.trans (by
      simpa only [coordinates.symm_apply_apply] using
        (coordinates.symm.inner_map_map b (coordinates u)).symm)
  rw [EuclideanRadialPair.pairing, hderF, hderF, hderT, hderT,
    ← coordinates.symm.inner_map_map]
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

/-- The actual native weak pairing agrees almost everywhere with the
classical pairing of the indicated representatives times squared height. -/
theorem pairing_ae (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) (z : ℍ) (Ω : Opens Plane)
    (hc : IsCompact (closure (Ω : Set Plane)))
    (hs : closure (Ω : Set Plane) ⊆ sheet G z) (F T : ℂ → ℝ)
    (hF : ContDiffOn ℝ 1 F UpperHalfPlane.upperHalfPlaneSet)
    (hT : ContDiffOn ℝ 1 T UpperHalfPlane.upperHalfPlaneSet)
    (hu : coordinateLift (fun w => Reference.value G A u (G.projection w)) =ᵐ[
      volume.restrict (Ω : Set Plane)] (F ∘ coordinates.symm))
    (hv : coordinateLift (fun w => Reference.value G A v (G.projection w)) =ᵐ[
      volume.restrict (Ω : Set Plane)] (T ∘ coordinates.symm)) :
    (fun p => pairing G A u v (liftPoint G p)) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun p => height p ^ 2 * EuclideanRadialPair.pairing F T (coordinates.symm p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hUpper : ∀ p ∈ (Ω : Set Plane), coordinates.symm p ∈ UpperHalfPlane.upperHalfPlaneSet :=
    fun p hp => sheet_subset_upper G z (hs (subset_closure hp))
  have hfc : ContDiffOn ℝ 1 (F ∘ coordinates.symm) Ω :=
    hF.comp coordinates.symm.toContinuousLinearEquiv.contDiff.contDiffOn hUpper
  have htc : ContDiffOn ℝ 1 (T ∘ coordinates.symm) Ω :=
    hT.comp coordinates.symm.toContinuousLinearEquiv.contDiff.contDiffOn hUpper
  have ha := NativeChartGradient.coordinateDifferential_ae G A u z Ω hc hs _ hfc hu
  have hb := NativeChartGradient.coordinateDifferential_ae G A v z Ω hc hs _ htc hv
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ha, hb] with p hp ha hb
  have hf' := (hF.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
    (hUpper p hp))).differentiableAt one_ne_zero
  have ht' := (hT.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
    (hUpper p hp))).differentiableAt one_ne_zero
  have hpair := (pairing_of_differentials hf' ht' ha hb).trans
    (NativeChartPair.pairing_eq G A u v z p (hs (subset_closure hp)))
  have hh : 0 < height p := hUpper p hp
  rw [hpair, density]
  field_simp [ne_of_gt hh]

end Bolza.KYBall.NativeUpperPair

#print axioms Bolza.KYBall.NativeUpperPair.pairing_ae
