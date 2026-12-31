/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
SPDX-License-Identifier: Apache-2.0

Adapted from https://github.com/TauCetiProject/TauCeti at
f98bd9c3c208db35fc8f57a4d28b8c152fb83008,
TauCeti/AlgebraicTopology/ThricePuncturedSphere/CyclicCover.lean, lines 319–340.
Changes: use the R2c covering, normalize the explicit lifts at the base point, and
state the permutations on ZMod 8.
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Fiber
public import Bolza.R2DCurvePeripheralMonodromy.Lift
public import Bolza.R2CCyclicCoverIdentification.Covering
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy.PeripheralActions

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2CCyclicCoverIdentification.Covering
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2DCurvePeripheralMonodromy.Fiber
open Bolza.R2DCurvePeripheralMonodromy.Lift

/-- Monodromy for the R2c projection at the common base point. -/
abbrev monodromy : FundamentalGroup U basePt →* Equiv.Perm Fiber :=
  projection_isCoveringMap.monodromyPerm basePt

private theorem monodromy_of_factorization (γ : Path basePt basePt) (m n : ℕ)
    (hγ : ∀ s : unitInterval, radicand (γ s) = radicand basePt * (wave s ^ m * otherFactor s ^ n))
    (k : ZMod 8) :
    monodromy (FundamentalGroup.fromPath (.mk γ)) (fiberPoint k) =
      fiberPoint (k + (m : ZMod 8)) := by
  have hw : (fiberPoint k).val.val.2 ^ 8 = radicand basePt := (fiberPoint k).val.property
  let Γ : C(unitInterval, Z) := peripheralLift γ m n hγ (fiberPoint k).val.val.2 hw
  have hprojection : projection ∘ Γ = (γ : unitInterval → U) := funext fun _ => rfl
  have hstart : Γ 0 = (fiberPoint k).val := by
    refine Subtype.ext (Prod.ext γ.source ?_)
    change (fiberPoint k).val.val.2 * liftMultiplier m n 0 = (fiberPoint k).val.val.2
    rw [liftMultiplier_zero, mul_one]
  have hend : Γ 1 = (fiberPoint (k + (m : ZMod 8))).val := by
    refine Subtype.ext (Prod.ext γ.target ?_)
    change (fiberPoint k).val.val.2 * liftMultiplier m n 1 =
      (fiberPoint (k + (m : ZMod 8))).val.val.2
    rw [liftMultiplier_one, fiberPoint_add_coord] <;> rfl
  apply Subtype.ext
  exact (projection_isCoveringMap.monodromy_eq_apply_one (γ := γ) (e := fiberPoint k)
    (Γ := Γ) hprojection hstart).trans hend

/-- The positive loop about 0 adds 1 to the label. -/
theorem monodromy_periph0 (k : ZMod 8) :
    monodromy periph0 (fiberPoint k) = fiberPoint (k + 1) :=
  monodromy_of_factorization loop0 1 4 radicand_loop0 k

/-- The positive loop about 1 adds 4 to the label. -/
theorem monodromy_periph1 (k : ZMod 8) :
    monodromy periph1 (fiberPoint k) = fiberPoint (k + 4) :=
  monodromy_of_factorization loop1 4 1 radicand_loop1 k

end Bolza.R2DCurvePeripheralMonodromy.PeripheralActions
