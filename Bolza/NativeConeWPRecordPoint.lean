/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberWalls

/-! The conformal coefficient in the graph chart above a record point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeWPRecordPoint

open Complex CurveAtlas GluedCurve

local notation "zAt" => ThinPartGnomonicChamber.chamberPoint
local notation "rectangle" => ThinPartGnomonicChamber.rectangle

/-- The point on the first sheet above an interior record point. -/
def center (p : ThinPartFermi.Plane) (hp : p ∈ rectangle) :
    NativeChamberWalls.Unbranched := by
  let a := ThinPartChamberSheets.parameter false (zAt p)
  refine ⟨NativeChamberSheetChart.toCurve a, ?_⟩
  change a.val.2 ≠ 0
  have hz := ThinPartGnomonicChamber.chamberPoint_bijOn.1 hp
  rw [show a.val = (zAt p, ThinPartChamberSheets.value false (zAt p)) from
    ThinPartChamberSheets.parameter_val false (zAt p) hz]
  exact ThinPartChamberSheets.value_nonzero false (zAt p)

/-- The first-sheet point belongs to its centered graph chart. -/
theorem center_mem (p : ThinPartFermi.Plane) (hp : p ∈ rectangle) :
    inclusion false (center p hp).1 ∈ (chart false (.graph (center p hp).1 (center p hp).2)).source := by
  simpa only [NativeChamberWalls.graphChart, ThinPartRealModel.chart_source] using
    NativeChamberWalls.mem_graphChart (center p hp)

/-- The actual conformal coefficient in the first-copy graph centered at the
record point. -/
def metricCoefficient (G : WPNativeBolzaEvaluation.Geometry)
    (p : ThinPartFermi.Plane) (hp : p ∈ rectangle) : ℝ :=
  G.rho false (.graph (center p hp).1 (center p hp).2)
    ⟨inclusion false (center p hp).1, center_mem p hp⟩

end Bolza.NativeConeWPRecordPoint

#print axioms Bolza.NativeConeWPRecordPoint.metricCoefficient
