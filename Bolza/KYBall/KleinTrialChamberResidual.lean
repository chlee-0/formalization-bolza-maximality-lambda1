/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualMomentJoin
import Bolza.KYBall.KleinResidualSideLoad

/-! Reduce the sum of the three squared chamber residuals to a single wedge moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialChamberResidual

open MeasureTheory Set
open scoped BigOperators
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi triangle)
open KleinResidualTriangles (vertexTriangle vertex_disk)
open KleinResidualSideCoordinates (sideReadout)
open KleinResidualWedgeMoments (wedge)
open KleinResidualSideLoad (sideLoad sideLoad_continuous shiftedLoad_readout residual_integral)
open OctagonTrialColumns (trialZ column triangle_defect)
open OctagonTrialCoordinates (inradiusSq sideCoordinates)
open KleinHomogeneousLoad (columnPoint column_value column_laplacian)
open KleinTrialLaplacian (laplacian)
open KleinOctagonLoad (shiftedVertexLoad shifted_trialZ_squared_density)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

theorem summed_residual (z : ℝ) :
    (∑ j : Fin 3, ∫ p in triangle, areaDensity p *
      (laplacian (fun q => column q j) p - z * column p j) ^ 2) =
      inradiusSq * ∫ p in wedge chi, sideLoad z p ^ 2 := by
  have hT : MeasurableSet triangle := by unfold triangle; measurability
  have hV : MeasurableSet vertexTriangle := by unfold vertexTriangle; measurability
  have hsub : vertexTriangle ⊆ Icc ((-1,-1) : Plane) (1,1) := by
    intro p hp
    have hd := vertex_disk hp
    unfold d at hd
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  let f (p : Plane) := (laplacian trialZ p - z * trialZ p) ^ 2
  have hs : Continuous sideReadout := by unfold sideReadout sideCoordinates; fun_prop
  have hc : Continuous (fun p => sideLoad z (sideReadout p) ^ 2) :=
    ((sideLoad_continuous z).comp hs).pow 2
  have hi : IntegrableOn (fun p => sideLoad z (sideReadout p) ^ 2) vertexTriangle :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hI : IntegrableOn (fun p => areaDensity p * f p) vertexTriangle := by
    apply hi.congr
    filter_upwards [ae_restrict_mem hV] with p hp
    change sideLoad z (sideReadout p) ^ 2 =
      areaDensity p * (laplacian trialZ p - z * trialZ p) ^ 2
    rw [shifted_trialZ_squared_density (vertex_disk hp), shiftedLoad_readout]
  calc
    _ = ∑ j : Fin 3, ∫ p in triangle, areaDensity p * f (columnPoint j p) := by
      apply Finset.sum_congr rfl
      intro j _
      apply setIntegral_congr_fun hT
      intro p hp
      change areaDensity p * (laplacian (fun q => column q j) p - z * column p j) ^ 2 =
        areaDensity p * f (columnPoint j p)
      rw [column_laplacian (triangle_defect hp) j, column_value]
    _ = _ := (KleinResidualMomentJoin.integral_columns f hI).trans (residual_integral z)

end Bolza.KYBall.KleinTrialChamberResidual

#print axioms Bolza.KYBall.KleinTrialChamberResidual.summed_residual
