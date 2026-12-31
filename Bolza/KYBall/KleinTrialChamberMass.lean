/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualMomentJoin
import Bolza.KYBall.KleinResidualSideMass
import Bolza.KYBall.KleinResidualWedgeMoments

/-! The sum of the three literal chamber masses is one exact polynomial moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialChamberMass

open MeasureTheory Set
open scoped BigOperators
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi triangle)
open KleinResidualTriangles (vertexTriangle vertex_disk)
open KleinResidualWedgeMoments (wedge)
open KleinResidualSideMass (sidePolynomial mass_integral)
open OctagonTrialCoordinates (inradiusSq)
open OctagonTrialColumns (trialZ column)
open OctagonResidualTrial (polynomial sideFactor)
open KleinHomogeneousLoad (columnPoint column_value)
open KleinOctagonLoad (vertexPolynomial trialZ_squared_density)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

private theorem vertexPolynomial_continuous : Continuous vertexPolynomial := by
  let s : Plane → ℝ := fun p => Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2)
  let w : Plane → ℝ := fun p => (p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4
  have hs : Continuous s := by unfold s; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hk : Continuous (fun p => sideFactor (s p) (w p) / 4000000000) := by unfold sideFactor; fun_prop
  change Continuous (fun p => polynomial (s p) (w p))
  unfold polynomial
  apply hk.mul
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul ((hs.sub continuous_const).pow i)).mul (hw.pow j)

theorem summed_mass :
    (∑ j : Fin 3, ∫ p in triangle, areaDensity p * column p j ^ 2) =
      inradiusSq * ∫ p in wedge chi, sidePolynomial p ^ 2 := by
  have hT : MeasurableSet vertexTriangle := by unfold vertexTriangle; measurability
  have hsub : vertexTriangle ⊆ Icc ((-1,-1) : Plane) (1,1) := by
    intro p hp
    have hd := vertex_disk hp
    unfold d at hd
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hi : IntegrableOn (fun p => vertexPolynomial p ^ 2) vertexTriangle :=
    ((vertexPolynomial_continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have ha : (fun p => vertexPolynomial p ^ 2) =ᵐ[volume.restrict vertexTriangle]
      (fun p => areaDensity p * trialZ p ^ 2) := by
    filter_upwards [ae_restrict_mem hT] with p hp
    exact (trialZ_squared_density (vertex_disk hp)).symm
  simp_rw [column_value]
  exact (KleinResidualMomentJoin.integral_columns (fun p => trialZ p ^ 2)
    (hi.congr ha)).trans mass_integral

end Bolza.KYBall.KleinTrialChamberMass

#print axioms Bolza.KYBall.KleinTrialChamberMass.summed_mass
