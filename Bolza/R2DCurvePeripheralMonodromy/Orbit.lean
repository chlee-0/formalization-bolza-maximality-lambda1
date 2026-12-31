/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Fiber

public section

namespace Bolza.R2DCurvePeripheralMonodromy.Orbit

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2DCurvePeripheralMonodromy.Fiber

theorem power_of_shift (ρ : FundamentalGroup U basePt →* Equiv.Perm Fiber)
    (hshift : ∀ k : ZMod 8, ρ periph0 (fiberPoint k) = fiberPoint (k + 1))
    (n : ℕ) (k : ZMod 8) :
    ρ (periph0 ^ n) (fiberPoint k) = fiberPoint (k + (n : ZMod 8)) := by
  induction n with
  | zero => rw [pow_zero, map_one, Equiv.Perm.one_apply, Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hshift, Nat.cast_succ, add_assoc]

/-- A shift by one gives a path between any two numbered points via a power below eight. -/
theorem transitive_of_shift (ρ : FundamentalGroup U basePt →* Equiv.Perm Fiber)
    (hshift : ∀ k : ZMod 8, ρ periph0 (fiberPoint k) = fiberPoint (k + 1))
    (x y : Fiber) :
    ∃ n : ℕ, n < 8 ∧ ρ (periph0 ^ n) x = y := by
  obtain ⟨j, rfl⟩ := fiberEquiv.surjective x
  obtain ⟨k, rfl⟩ := fiberEquiv.surjective y
  refine ⟨(k - j).val, ZMod.val_lt _, ?_⟩
  change ρ (periph0 ^ (k - j).val) (fiberPoint j) = fiberPoint k
  rw [power_of_shift ρ hshift, ZMod.natCast_zmod_val, add_comm j (k - j), sub_add_cancel]

end Bolza.R2DCurvePeripheralMonodromy.Orbit
