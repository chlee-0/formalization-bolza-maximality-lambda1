/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleDecomposition.SideArea

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.CuffVolume

open Set MeasureTheory HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleDecomposition.SewnSides ThetaFamily.DoubleDecomposition.SideArea
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleArea ThetaFamily.OrbitSurface.DoubleNativeVolume
open ThetaFamily.OrbitSurface.DoubleVolumeData

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The sum of the two inclusions assigns no mass to the common cuff traces. -/
theorem cuff_traces_null (l : Lengths) (t : Triple) :
    PaperSkeleton.Model.volume (closedDoubleSurface l t)
      (closedDoubleHomeomorph l t ⁻¹' sewnCuffs (thetaHexagon l) t) = 0 := by
  let e := closedDoubleHomeomorph l t
  have hm : MeasurableSet (sewnCuffs (thetaHexagon l) t) := by
    rw [← compl_compl (sewnCuffs (thetaHexagon l) t), ← sewnSides_complement]
    exact ((sewnSide_open _ _ false).union (sewnSide_open _ _ true)).measurableSet.compl
  rw [← Measure.map_apply e.continuous.measurable hm]
  change closedDoubleNativeVolume l t (sewnCuffs (thetaHexagon l) t) = 0
  rw [closedDouble_volume_transport, sewnVolume, Measure.add_apply,
    Measure.map_apply (incl_continuous _ _ false).measurable hm,
    Measure.map_apply (incl_continuous _ _ true).measurable hm]
  have hpre (b : Bool) : incl (thetaHexagon l) t b ⁻¹' sewnCuffs (thetaHexagon l) t =
      ThetaFamily.DoubleDecomposition.PantsInterior.pantsCuffs (thetaHexagon l) :=
    Set.ext (incl_mem_sewnCuffs _ _ b)
  rw [hpre false, hpre true, pantsCuffs_null, add_zero]

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.CuffVolume
