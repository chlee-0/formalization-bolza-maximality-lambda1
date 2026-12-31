/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.ClosedDouble
public import Bolza.ThetaFamily.OrbitSurface.NativeTransport
public import Bolza.ThetaFamily.OrbitSurface.DoubleVolumeData

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.DoubleNativeVolume

open MeasureTheory
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.Model
open ThetaFamily.Double
open ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.NativeTransport

theorem closedDouble_volume_eq_native (l : Lengths) (t : Triple) :
    PaperSkeleton.Model.volume (closedDoubleSurface l t) =
      ThinPartAmbientVolume.metricVolume (closedDoubleSurface l t).group
        (closedDoubleSurface l t).disjoint := by
  have h := (quotient_volume (closedDoubleSurface l t)).map_eq
  exact h.symm.trans Measure.map_id

/-- The actual native surface measure, transported to the original sewn double. -/
def closedDoubleNativeVolume (l : Lengths) (t : Triple) :
    Measure (Double (thetaHexagon l) t) :=
  Measure.map (closedDoubleHomeomorph l t) (PaperSkeleton.Model.volume (closedDoubleSurface l t))

end Bolza.ThetaFamily.OrbitSurface.DoubleNativeVolume
