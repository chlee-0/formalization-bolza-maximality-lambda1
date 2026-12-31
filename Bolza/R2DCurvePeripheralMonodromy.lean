/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.PeripheralActions
public import Bolza.R2DCurvePeripheralMonodromy.Orbit
public import Bolza.R2DCurvePeripheralMonodromy.Stabilizer

/-!
Peripheral monodromy of the cyclic cover on the curve side.

R2c identifies this restriction with the cyclic projection. The triangle-side
marking, generation and comparison of the two covers are downstream of this calculation.
-/

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2CCyclicCoverIdentification.Covering
open Loops Fiber ClosedLift

/-- Monodromy for the R2c projection at the common base point. -/
abbrev monodromy : FundamentalGroup U basePt →* Equiv.Perm Fiber :=
  PeripheralActions.monodromy

/-- The positive loop about 0 adds 1 to the label. -/
theorem monodromy_periph0 (k : ZMod 8) :
    monodromy periph0 (fiberPoint k) = fiberPoint (k + 1) :=
  PeripheralActions.monodromy_periph0 k

/-- The positive loop about 1 adds 4 to the label. -/
theorem monodromy_periph1 (k : ZMod 8) :
    monodromy periph1 (fiberPoint k) = fiberPoint (k + 4) :=
  PeripheralActions.monodromy_periph1 k

theorem monodromy_periph0_pow (n : ℕ) (k : ZMod 8) :
    monodromy (periph0 ^ n) (fiberPoint k) = fiberPoint (k + (n : ZMod 8)) :=
  Orbit.power_of_shift monodromy monodromy_periph0 n k

/-- A power with exponent less than eight of the loop about 0 joins any two fibre points. -/
theorem fiber_transitive (x y : Fiber) :
    ∃ n : ℕ, n < 8 ∧ monodromy (periph0 ^ n) x = y :=
  Orbit.transitive_of_shift monodromy monodromy_periph0 x y

/-- The pointed fundamental-group image used by the lifting criterion is the
stabilizer of label zero. -/
theorem stabilizer_eq_range :
    letI := projection_isCoveringMap.fundamentalGroupMulAction basePt
    MulAction.stabilizer (FundamentalGroup U basePt) (fiberPoint 0) =
      (FundamentalGroup.mapOfEq projectionMap (x := (fiberPoint 0).val) (y := basePt)
        (projection_fiberPoint 0)).range :=
  Stabilizer.stabilizer_eq_range

end Bolza.R2DCurvePeripheralMonodromy
