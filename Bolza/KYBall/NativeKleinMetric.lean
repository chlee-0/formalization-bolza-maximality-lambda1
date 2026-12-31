/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialCoordinateSwap
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.KleinFermiChart
import Bolza.ThinPartSourceChartGram

/-! Metric and Gram density in the actual marked Klein parametrization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.KYBall.NativeKleinMetric

open Bundle GluedCurve
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartFermiCovering (realTangent liftTangent lift_realTangent lift_analytic)
open KleinTrialCoordinateSwap (swap)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open Integrals.KleinFermiChart (toFermi toFermi_metric toFermi_eq differentiableAt_toFermi)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "d" => KleinDensity.d

/-- The inverse Klein coordinates in marked axis order, before projecting to the surface. -/
def upperPoint : Plane → ℍ := ThinPartFermi.lift 1 ∘ toFermi ∘ swap

/-- Project the marked inverse Klein coordinates using the actual native cover. -/
def point (G : Geometry) (I : ℍ ≃ᵢ ℍ) : Plane → Space :=
  G.projection ∘ I ∘ upperPoint

private theorem swap_defect (p : Plane) : d (swap p) = d p := by
  change 1 - p.2 * p.2 - p.1 * p.1 = 1 - p.1 * p.1 - p.2 * p.2
  ring

/-- The forward coordinates of the marked inverse map on the open disk. -/
theorem coordinates_upperPoint {p : Plane} (hp : 0 < d p) :
    KleinOctagonMirrors.coordinates (upperPoint p) = p := by
  have hq : 0 < d (swap p) := by rwa [swap_defect]
  change KleinOctagonMirrors.coordinates (ThinPartFermi.lift 1 (toFermi (swap p))) = p
  rw [toFermi_eq _ hq, ThinPartFermi.inverse_right 1 one_ne_zero,
    KleinTrialCoordinateSwap.octagon_coordinates, KleinDensity.project_lift]
  rfl

/-- The actual source metric in the marked Klein coordinates. The choice
of the marking isometry is also the one used by the point map. -/
theorem metric (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p)
    (u v : Plane) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    inner ℝ (mfderiv P P (point G I) p u) (mfderiv P P (point G I) p v) =
      (u.1 * v.1 + u.2 * v.2) / d p +
        (p.1 * u.1 + p.2 * u.2) * (p.1 * v.1 + p.2 * v.2) / (d p) ^ 2 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hq : 0 < d (swap p) := by rwa [swap_defect]
  let ψ : Plane → Plane := toFermi ∘ swap
  let L : Plane → ℍ := ThinPartFermi.lift 1
  have hψ : DifferentiableAt ℝ ψ p :=
    (differentiableAt_toFermi _ hq).comp p swap.differentiableAt
  have hψd : fderiv ℝ ψ p =
      (fderiv ℝ toFermi (swap p)).comp swap := by
    exact ((differentiableAt_toFermi _ hq).hasFDerivAt.comp p swap.hasFDerivAt).fderiv
  have hL : MDifferentiableAt P C L (ψ p) :=
    ((lift_analytic 1).mdifferentiable (by simp)) _
  have hUL : MDifferentiableAt P C upperPoint p := hL.comp p hψ.mdifferentiableAt
  have hI : MDifferentiableAt C C I (upperPoint p) :=
    (ThinPartIsometryAnalytic.isometry_analytic I).mdifferentiable (by simp) _
  have hPr : MDifferentiableAt C P G.projection (I (upperPoint p)) :=
    (G.localDiffeo (I (upperPoint p))).contMDiffAt.mdifferentiableAt (by simp)
  have hlift (w : Plane) :
      mfderiv P C upperPoint p w = liftTangent 1 (ψ p) (fderiv ℝ ψ p w) := by
    have h := mfderiv_comp_apply_of_eq p hL hψ.mdifferentiableAt rfl w
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hpoint (w : Plane) :
      mfderiv P P (point G I) p w =
        mfderiv C P G.projection (I (upperPoint p))
          (mfderiv C C I (upperPoint p) (mfderiv P C upperPoint p w)) := by
    unfold point
    rw [mfderiv_comp_apply_of_eq p hPr (hI.comp p hUL) rfl w,
      mfderiv_comp_apply_of_eq p hI hUL rfl w]
  rw [hpoint u, hpoint v,
    LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback,
    ThinPartIsometryAnalytic.tangent_metric I (upperPoint p)]
  rw [hlift u, hlift v, hψd]
  change ThinPartFermi.upperMetric (ThinPartFermi.lift 1 (toFermi (swap p)))
    (realTangent _ (liftTangent 1 (toFermi (swap p)) (fderiv ℝ toFermi (swap p) (swap u))))
    (realTangent _ (liftTangent 1 (toFermi (swap p)) (fderiv ℝ toFermi (swap p) (swap v)))) = _
  rw [lift_realTangent, lift_realTangent]
  simp only [← ThinPartFermi.actual_fderiv, ThinPartFermi.pullback_metric]
  rw [toFermi_metric _ _ _ hq, swap_defect]
  change (u.2 * v.2 + u.1 * v.1) / d p +
      (p.2 * u.2 + p.1 * u.1) * (p.2 * v.2 + p.1 * v.1) / (d p) ^ 2 = _
  ring

/-- The actual source Gram density in the marked Klein coordinates. -/
theorem density (G : Geometry) (I : ℍ ≃ᵢ ℍ) {p : Plane} (hp : 0 < d p) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    ThinPartSourceChartGram.density (point G I) p = KleinNativeVolume.areaDensity p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hg : ThinPartSourceChartGram.gram (point G I) p = KleinDensity.gram p hp := by
    ext i j
    unfold ThinPartSourceChartGram.gram KleinDensity.gram
    rw [metric G I hp, KleinDensity.pullback_metric p _ _ hp]
    rfl
  rw [ThinPartSourceChartGram.density, hg, KleinDensity.gram_area]
  rfl

end Bolza.KYBall.NativeKleinMetric

#print axioms Bolza.KYBall.NativeKleinMetric.coordinates_upperPoint
#print axioms Bolza.KYBall.NativeKleinMetric.metric
#print axioms Bolza.KYBall.NativeKleinMetric.density
