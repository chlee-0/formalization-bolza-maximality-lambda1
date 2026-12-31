/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinOctagonLoad
import Bolza.KYBall.KleinResidualSideCoordinates
import Bolza.KYBall.KleinResidualTriangles

/-! Transport the squared trial mass to the polynomial on the normalized wedge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualSideMass

open Set MeasureTheory
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinResidualTriangles (vertexTriangle vertex_disk)
open KleinResidualSideCoordinates (sideReadout integral_sideReadout image_wedge)
open OctagonTrialCoordinates (inradiusSq sideCoordinates radiusSq_sideCoordinates omega_sideCoordinates)
open OctagonResidualTrial (polynomial radiusSq omega)
open OctagonTrialColumns (trialZ)
open KleinOctagonLoad (vertexPolynomial trialZ_squared_density)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

/-- The original trial polynomial evaluated on normalized side coordinates. -/
def sidePolynomial (p : Plane) : ℝ := polynomial (radiusSq p.1 p.2) (omega p.1 p.2)

theorem vertexPolynomial_readout (p : Plane) :
    vertexPolynomial p = sidePolynomial (sideReadout p) := by
  unfold sideReadout sidePolynomial
  dsimp only
  rw [show radiusSq (sideCoordinates p.1 p.2).1 (-(sideCoordinates p.1 p.2).2) =
      radiusSq (sideCoordinates p.1 p.2).1 (sideCoordinates p.1 p.2).2 by
        unfold radiusSq; ring,
    show omega (sideCoordinates p.1 p.2).1 (-(sideCoordinates p.1 p.2).2) =
      omega (sideCoordinates p.1 p.2).1 (sideCoordinates p.1 p.2).2 by
        unfold omega; ring,
    radiusSq_sideCoordinates, omega_sideCoordinates]
  rfl

/-- The common area factor relates the literal vertex mass to the exact
unweighted side-normal moment used in the residual comparison. -/
theorem mass_integral :
    (∫ p in vertexTriangle, areaDensity p * trialZ p ^ 2) =
      inradiusSq * ∫ p in {p : Plane | 0 < p.2 ∧ p.2 < chi * p.1 ∧ p.1 < 1},
        sidePolynomial p ^ 2 := by
  have hV : MeasurableSet vertexTriangle := by unfold vertexTriangle; measurability
  calc
    _ = ∫ p in vertexTriangle, sidePolynomial (sideReadout p) ^ 2 := by
      apply setIntegral_congr_fun hV
      intro p hp
      change areaDensity p * trialZ p ^ 2 = sidePolynomial (sideReadout p) ^ 2
      rw [trialZ_squared_density (vertex_disk hp), vertexPolynomial_readout]
    _ = _ := by
      rw [integral_sideReadout hV (fun p => sidePolynomial p ^ 2)]
      rw [show sideReadout '' vertexTriangle = _ from image_wedge]

end Bolza.KYBall.KleinResidualSideMass

#print axioms Bolza.KYBall.KleinResidualSideMass.vertexPolynomial_readout
#print axioms Bolza.KYBall.KleinResidualSideMass.mass_integral
