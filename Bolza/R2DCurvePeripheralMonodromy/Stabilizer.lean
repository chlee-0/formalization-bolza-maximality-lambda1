/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Fiber
public import Bolza.R2DCurvePeripheralMonodromy.ClosedLift

public section

namespace Bolza.R2DCurvePeripheralMonodromy.Stabilizer

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2CCyclicCoverIdentification.Covering
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2DCurvePeripheralMonodromy.Fiber
open Bolza.R2DCurvePeripheralMonodromy.ClosedLift

/-- The pointed fundamental-group image used by the lifting criterion is the
stabilizer of label zero. -/
theorem stabilizer_eq_range :
    letI := projection_isCoveringMap.fundamentalGroupMulAction basePt
    MulAction.stabilizer (FundamentalGroup U basePt) (fiberPoint 0) =
      (FundamentalGroup.mapOfEq projectionMap (x := (fiberPoint 0).val) (y := basePt)
        (projection_fiberPoint 0)).range := by
  letI := projection_isCoveringMap.fundamentalGroupMulAction basePt
  apply Subgroup.ext
  intro γ
  change projection_isCoveringMap.monodromyPerm basePt γ (fiberPoint 0) = fiberPoint 0 ↔
    γ ∈ (FundamentalGroup.mapOfEq projectionMap (x := (fiberPoint 0).val) (y := basePt)
      (projection_fiberPoint 0)).range
  exact fixed_iff_mem_range (fiberPoint 0).val (projection_fiberPoint 0) γ

end Bolza.R2DCurvePeripheralMonodromy.Stabilizer
