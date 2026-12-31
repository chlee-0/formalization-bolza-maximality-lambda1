/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleRadialCollapse
import all Bolza.TorusSideHandleRadialCollapse
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleCollapseSign

open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)
open PaperSkeleton.BersDraft.CutTopologyHalfPatches (signedValue)
open TorusSideHandleRadialCollapse

/-- The continuous collar collapse preserves the selected weak sign. -/
theorem collapseRadius_nonnegative (b : Bool) (u : Radial)
    (h : 0 ≤ signedValue b u.val) : 0 ≤ signedValue b (collapseRadius u).val := by
  cases b
  · change 0 ≤ -u.val at h
    change 0 ≤ -(positivePart u.val - positivePart (-u.val))
    rw [positivePart_of_nonpos (neg_nonneg.mp h), zero_sub, neg_neg]
    exact le_max_left _ _
  · change 0 ≤ u.val at h
    change 0 ≤ positivePart u.val - positivePart (-u.val)
    rw [positivePart_of_nonpos (neg_nonpos.mpr h), sub_zero]
    exact le_max_left _ _

/-- Both retained bank radii map to the central cuff. -/
theorem collapseRadius_zero_of_abs_le_one (u : Radial) (h : |u.val| ≤ 1) :
    (collapseRadius u).val = 0 := by
  have hz (r : ℝ) (hr : r ≤ 1) : positivePart r = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (sub_nonpos.mpr hr))
  change positivePart u.val - positivePart (-u.val) = 0
  rw [hz _ (abs_le.mp h).2, hz _ (neg_le.mpr (abs_le.mp h).1), sub_zero]

end Bolza.TorusSideHandleCollapseSign
