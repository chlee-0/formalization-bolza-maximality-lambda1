/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinHomogeneousLoad
import Bolza.KYBall.KleinColumnVolume
import Bolza.KYBall.KleinResidualTriangles

/-! Join the three integration-chamber moments at a common vertex-axis trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Bolza.KYBall.KleinResidualMomentJoin

open Set MeasureTheory
open ThinPartFermi (Plane)
open KleinOctagonSquare (triangle)
open OctagonTrialColumns (swapZX swapXY triangle_defect)
open KleinHomogeneousLoad (columnPoint)
open KleinResidualTriangles (vertexTriangle middleTriangle outerTriangle)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

private theorem triangle_measurable : MeasurableSet triangle := by
  unfold triangle
  measurability

private theorem xy_image_measurable : MeasurableSet (swapXY '' triangle) := by
  have he : swapXY '' triangle = swapXY ⁻¹' triangle := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change swapXY (swapXY q) ∈ triangle
      rwa [OctagonTrialColumns.swapXY_involutive]
    · intro hp
      exact ⟨swapXY p, hp, OctagonTrialColumns.swapXY_involutive p⟩
  rw [he]
  exact (show Continuous swapXY by unfold swapXY; fun_prop).measurable triangle_measurable

/-- The area-weighted integrals on the three literal columns sum to
one integral on the full vertex triangle. -/
theorem integral_columns (f : Plane → ℝ)
    (hf : IntegrableOn (fun p => areaDensity p * f p) vertexTriangle) :
    (∑ i : Fin 3, ∫ p in triangle, areaDensity p * f (columnPoint i p)) =
      ∫ p in vertexTriangle, areaDensity p * f p := by
  have hX : (∫ p in middleTriangle, areaDensity p * f p) =
      ∫ p in triangle, areaDensity p * f (swapZX p) := by
    rw [← KleinResidualTriangles.image_swapZX]
    exact KleinColumnVolume.integral_swapZX triangle_measurable (fun _ hp => triangle_defect hp) f
  have hY : (∫ p in outerTriangle, areaDensity p * f p) =
      ∫ p in triangle, areaDensity p * f (swapZX (swapXY p)) := by
    rw [← KleinResidualTriangles.image_swapZX_swapXY, Set.image_comp]
    refine (KleinColumnVolume.integral_swapZX xy_image_measurable ?_ f).trans
      (KleinColumnVolume.integral_swapXY triangle_measurable (f ∘ swapZX))
    rintro p ⟨q,hq,rfl⟩
    rw [OctagonTrialColumns.swapXY_defect]
    exact triangle_defect hq
  rw [KleinResidualTriangles.integral_vertex_partition hf, hX, hY, Fin.sum_univ_three]
  change (∫ p in triangle, areaDensity p * f (swapZX p)) +
    (∫ p in triangle, areaDensity p * f (swapZX (swapXY p))) +
       ∫ p in triangle, areaDensity p * f p = _
  ring

end Bolza.KYBall.KleinResidualMomentJoin

#print axioms Bolza.KYBall.KleinResidualMomentJoin.integral_columns
