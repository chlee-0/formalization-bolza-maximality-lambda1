/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.FanAngles
public import Bolza.HyperbolicPolygons.FanOverlap

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.AreaComplete
open scoped UpperHalfPlane
open MeasureTheory Hexagon Area

/-- The four native triangles give the required geometric fan. -/
theorem fourTriangleFan (H : RightAngledHexagon) : FourTriangleFan H :=
  ⟨FanCoverage.fan_cover H, FanOverlap.fan_disjoint_ae H, FanAngles.fan_angles_partition H⟩

/-- The volume of the actual half-plane intersection is π. -/
theorem hexagon_area_eq_pi (H : RightAngledHexagon) :
    ((volume : Measure ℍ) (region H)).toReal = Real.pi :=
  hexagon_area_eq_pi_of_fan H (fourTriangleFan H)

end Bolza.HyperbolicPolygons.AreaComplete
