/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
SPDX-License-Identifier: Apache-2.0

Adapted from https://github.com/TauCetiProject/TauCeti at
f98bd9c3c208db35fc8f57a4d28b8c152fb83008,
TauCeti/AlgebraicTopology/ThricePuncturedSphere/CyclicCover.lean, lines 147–220.
Changes: specialize to the R2c cover, use ZMod 8, and give the equivalence from labels to points.
-/
module

public import Bolza.R2DCurvePeripheralMonodromy.Loops
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Bolza.R2DCurvePeripheralMonodromy.Fiber

open Bolza.R2CCyclicCoverIdentification.Base
open Bolza.R2DCurvePeripheralMonodromy.Loops

abbrev Fiber := ↥(projection ⁻¹' ({basePt} : Set U))

/-- The positive primitive eighth root of unity. -/
def zeta8 : ℂ := Complex.exp (fullTurn / 8)

theorem zeta8_primitive : IsPrimitiveRoot zeta8 8 :=
  Complex.isPrimitiveRoot_exp 8 (by norm_num)

theorem zeta8_pow_mod (m : ℕ) : zeta8 ^ (m % 8) = zeta8 ^ m := by
  simpa only [← zeta8_primitive.eq_orderOf] using pow_mod_orderOf zeta8 m

/-- The root whose label is zero, using log(-1/2) = log(1/2) + πi. -/
def w0 : ℂ :=
  Complex.exp ((Complex.log (1 / 2) + 4 * (Complex.log (1 / 2) + (Real.pi : ℂ) * Complex.I)) / 8)

theorem w0_pow : w0 ^ 8 = radicand basePt := by
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hexp : Complex.exp (4 * (Complex.log (1 / 2) + (Real.pi : ℂ) * Complex.I)) =
      Complex.exp (Complex.log (1 / 2) + (Real.pi : ℂ) * Complex.I) ^ 4 := by
    simpa only [Nat.cast_ofNat] using
      Complex.exp_natCast_mul 4 (Complex.log (1 / 2) + (Real.pi : ℂ) * Complex.I)
  rw [w0, exp_div_eight_pow, Complex.exp_add, hexp, Complex.exp_add,
    Complex.exp_log hhalf, Complex.exp_pi_mul_I]
  change (1 / 2 : ℂ) * (1 / 2 * -1) ^ 4 = (1 / 2 : ℂ) * (1 / 2 - 1) ^ 4
  ring

theorem w0_ne_zero : w0 ≠ 0 := Complex.exp_ne_zero _

theorem fiberPoint_pow (k : ZMod 8) : (zeta8 ^ k.val * w0) ^ 8 = radicand basePt := by
  rw [mul_pow, pow_right_comm zeta8 k.val 8, zeta8_primitive.pow_eq_one, one_pow, one_mul, w0_pow]

/-- The fibre point with second coordinate ζ₈ ^ k.val * w₀. -/
def fiberPoint (k : ZMod 8) : Fiber :=
  ⟨⟨(basePt, zeta8 ^ k.val * w0), fiberPoint_pow k⟩, rfl⟩

theorem projection_fiberPoint (k : ZMod 8) : projection (fiberPoint k).val = basePt := rfl

theorem fiberPoint_coord (k : ZMod 8) : (fiberPoint k).val.val.2 = zeta8 ^ k.val * w0 := rfl

theorem fiberPoint_zero_coord : (fiberPoint 0).val.val.2 = w0 := by
  simp [fiberPoint_coord]

theorem fiberPoint_injective : Function.Injective fiberPoint := by
  intro j k h
  have hcoord := congrArg (fun z : Fiber => z.val.val.2) h
  change zeta8 ^ j.val * w0 = zeta8 ^ k.val * w0 at hcoord
  exact ZMod.val_injective 8 (zeta8_primitive.pow_inj (ZMod.val_lt j) (ZMod.val_lt k)
    (mul_right_cancel₀ w0_ne_zero hcoord))

theorem fiberPoint_surjective : Function.Surjective fiberPoint := by
  intro z
  have ht : z.val.val.1 = basePt := z.property
  have hz : z.val.val.2 ^ 8 = radicand basePt := z.val.property.trans (congrArg radicand ht)
  have hpow : (z.val.val.2 / w0) ^ 8 = 1 := by
    rw [div_pow, hz, ← w0_pow, div_self (pow_ne_zero 8 w0_ne_zero)]
  obtain ⟨j, hj, he⟩ := zeta8_primitive.eq_pow_of_pow_eq_one hpow
  refine ⟨(j : ZMod 8), Subtype.ext (Subtype.ext (Prod.ext ht.symm ?_))⟩
  rw [fiberPoint_coord, ZMod.val_natCast_of_lt hj, he, div_mul_cancel₀ _ w0_ne_zero]

/-- Numbering of the entire fibre with the positive root of unity ζ₈. -/
def fiberEquiv : ZMod 8 ≃ Fiber :=
  Equiv.ofBijective fiberPoint ⟨fiberPoint_injective, fiberPoint_surjective⟩

theorem fiberEquiv_apply (k : ZMod 8) : fiberEquiv k = fiberPoint k := rfl

theorem fiberPoint_add_coord (k : ZMod 8) (m : ℕ) :
    (fiberPoint (k + (m : ZMod 8))).val.val.2 = (fiberPoint k).val.val.2 * zeta8 ^ m := by
  have hk : k + (m : ZMod 8) = ((k.val + m : ℕ) : ZMod 8) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [fiberPoint_coord, fiberPoint_coord, hk, ZMod.val_natCast, zeta8_pow_mod, pow_add]
  ac_rfl

end Bolza.R2DCurvePeripheralMonodromy.Fiber
