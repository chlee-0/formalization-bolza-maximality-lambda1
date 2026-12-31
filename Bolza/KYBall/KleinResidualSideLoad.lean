/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualSideMass
import Bolza.KYBall.KleinResidualWedgeMoments

/-! The normalized side-coordinate expression for the weighted residual load. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualSideLoad

open Set MeasureTheory
open scoped ContDiff BigOperators
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinResidualTriangles (vertexTriangle vertex_disk)
open KleinResidualSideCoordinates
open KleinResidualSideMass (sidePolynomial vertexPolynomial_readout)
open KleinResidualWedgeMoments (wedge)
open OctagonTrialCoordinates (inradiusSq sideCoordinates radiusSq_sideCoordinates)
open OctagonResidualTrial (polynomial radiusSq omega sideFactor coefficients)
open OctagonTrialColumns (trialZ)
open KleinOctagonLoad (shiftedVertexLoad vertexPolynomial shifted_trialZ_squared_density)
open KleinTrialLaplacian (laplacian euler)
open ThinPartConformalLaplacian (flatLaplacian)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

private theorem sidePolynomial_smooth : ContDiff ℝ 2 sidePolynomial := by
  let s : Plane → ℝ := fun p => radiusSq p.1 p.2
  let w : Plane → ℝ := fun p => omega p.1 p.2
  have hs : ContDiff ℝ 2 s := by unfold s radiusSq; fun_prop
  have hw : ContDiff ℝ 2 w := by unfold w omega; fun_prop
  have hK : ContDiff ℝ 2 (fun p => sideFactor (s p) (w p) / 4000000000) := by
    unfold sideFactor
    fun_prop
  change ContDiff ℝ 2 (fun p => polynomial (s p) (w p))
  unfold polynomial
  apply hK.mul
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul ((hs.sub contDiff_const).pow i)).mul (hw.pow j)

/-- The scalar defect after rescaling the plane by the Klein inradius. -/
def sideDefect (p : Plane) : ℝ := 1 - radiusSq p.1 p.2 / Real.sqrt 2

private theorem sideDefect_readout (p : Plane) : sideDefect (sideReadout p) = d p := by
  unfold sideDefect sideReadout
  dsimp only
  rw [show radiusSq (sideCoordinates p.1 p.2).1 (-(sideCoordinates p.1 p.2).2) =
      radiusSq (sideCoordinates p.1 p.2).1 (sideCoordinates p.1 p.2).2 by unfold radiusSq; ring,
    radiusSq_sideCoordinates, mul_comm (Real.sqrt 2),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne', d]
  ring

/-- The differential expression in normalized side coordinates, after
removing the radial weight `d^(3/4)`. -/
def sideLoad (z : ℝ) (p : Plane) : ℝ :=
  sideDefect p * (euler (euler sidePolynomial) p + 4 * euler sidePolynomial p +
    inradiusSq⁻¹ * flatLaplacian sidePolynomial p) +
      (-3 / 4 + (15 / 4) * sideDefect p - z) * sidePolynomial p

theorem sideLoad_continuous (z : ℝ) : Continuous (sideLoad z) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hs : ContDiffAt ℝ 2 sidePolynomial p := sidePolynomial_smooth.contDiffAt
  have hD : ContDiffAt ℝ 1 (fderiv ℝ sidePolynomial) p := hs.fderiv_right (by norm_num)
  have hE : ContDiffAt ℝ 1 (euler sidePolynomial) p := hD.clm_apply contDiffAt_id
  have hEE : ContinuousAt (euler (euler sidePolynomial)) p :=
    (hE.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_id
  have hsecond (v : Plane) : ContinuousAt (fun q => fderiv ℝ (fun r => fderiv ℝ sidePolynomial r v) q v) p :=
    ((hD.clm_apply (contDiffAt_const (c := v))).fderiv_right
      (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hF : ContinuousAt (flatLaplacian sidePolynomial) p :=
    ((hsecond (1, 0)).add (hsecond (0, 1))).neg
  have hd : ContinuousAt sideDefect p := by unfold sideDefect radiusSq; fun_prop
  unfold sideLoad
  exact (hd.mul ((hEE.add (continuousAt_const.mul hE.continuousAt)).add
    (continuousAt_const.mul hF))).add
    (((continuousAt_const.add (continuousAt_const.mul hd)).sub continuousAt_const).mul hs.continuousAt)

theorem shiftedLoad_readout (z : ℝ) (p : Plane) :
    shiftedVertexLoad z p = sideLoad z (sideReadout p) := by
  have he : vertexPolynomial = sidePolynomial ∘ sideReadout :=
    funext vertexPolynomial_readout
  have hs : ContDiffAt ℝ 2 sidePolynomial (sideReadout p) := sidePolynomial_smooth.contDiffAt
  unfold shiftedVertexLoad sideLoad
  rw [he, euler_second_readout hs, euler_readout (hs.differentiableAt (by norm_num)),
    flat_readout hs, sideDefect_readout] <;> rfl

/-- The squared load and the squared mass acquire the identical area
factor when transported to the side-normal wedge. -/
theorem residual_integral (z : ℝ) :
    (∫ p in vertexTriangle, areaDensity p * (laplacian trialZ p - z * trialZ p) ^ 2) =
      inradiusSq * ∫ p in wedge chi, sideLoad z p ^ 2 := by
  have hV : MeasurableSet vertexTriangle := by unfold vertexTriangle; measurability
  calc
    _ = ∫ p in vertexTriangle, sideLoad z (sideReadout p) ^ 2 := by
      apply setIntegral_congr_fun hV
      intro p hp
      change areaDensity p * (laplacian trialZ p - z * trialZ p) ^ 2 = sideLoad z (sideReadout p) ^ 2
      rw [shifted_trialZ_squared_density (vertex_disk hp), shiftedLoad_readout]
    _ = _ := by
      rw [integral_sideReadout hV (fun p => sideLoad z p ^ 2)]
      rw [show sideReadout '' vertexTriangle = wedge chi from image_wedge]

end Bolza.KYBall.KleinResidualSideLoad

#print axioms Bolza.KYBall.KleinResidualSideLoad.shiftedLoad_readout
#print axioms Bolza.KYBall.KleinResidualSideLoad.residual_integral

#print axioms Bolza.KYBall.KleinResidualSideLoad.sideLoad_continuous
