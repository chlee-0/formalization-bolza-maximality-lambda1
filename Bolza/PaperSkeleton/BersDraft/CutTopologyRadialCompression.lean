/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression

open Set Topology

private def forward (x : ℝ) : ℝ := max x (1 + x / 3)

private def backward (y : ℝ) : ℝ := min y (3 * (y - 1))

private theorem forward_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    forward x ∈ Ioo (1 : ℝ) 2 :=
  ⟨lt_max_of_lt_right (by linarith only [hx.1]), max_lt hx.2 (by linarith only [hx.2])⟩

private theorem backward_mem {y : ℝ} (hy : y ∈ Ioo (1 : ℝ) 2) :
    backward y ∈ Ioo (0 : ℝ) 2 :=
  ⟨lt_min (by linarith only [hy.1]) (by linarith only [hy.1]),
    (min_le_left _ _).trans_lt hy.2⟩

private theorem backward_forward (x : ℝ) : backward (forward x) = x := by
  by_cases h : x ≤ 3 / 2
  · have hmax : x ≤ 1 + x / 3 := by linarith only [h]
    have hmin : 3 * (1 + x / 3 - 1) ≤ 1 + x / 3 := by linarith only [h]
    rw [forward, max_eq_right hmax, backward, min_eq_right hmin]
    ring
  · have hx := le_of_not_ge h
    have hmax : 1 + x / 3 ≤ x := by linarith only [hx]
    have hmin : x ≤ 3 * (x - 1) := by linarith only [hx]
    rw [forward, max_eq_left hmax, backward, min_eq_left hmin]

private theorem forward_backward (y : ℝ) : forward (backward y) = y := by
  by_cases h : y ≤ 3 / 2
  · have hmin : 3 * (y - 1) ≤ y := by linarith only [h]
    have hmax : 3 * (y - 1) ≤ 1 + (3 * (y - 1)) / 3 := by linarith only [h]
    rw [backward, min_eq_right hmin, forward, max_eq_right hmax]
    ring
  · have hy := le_of_not_ge h
    have hmin : y ≤ 3 * (y - 1) := by linarith only [hy]
    have hmax : 1 + y / 3 ≤ y := by linarith only [hy]
    rw [backward, min_eq_left hmin, forward, max_eq_left hmax]

/-- Compress the positive open half-tube to the retained open radial interval.
The compression fixes all radii at or above three halves. -/
@[no_expose] def positiveCompression : Ioo (0 : ℝ) 2 ≃ₜ Ioo (1 : ℝ) 2 where
  toFun x := ⟨forward x.val, forward_mem x.property⟩
  invFun y := ⟨backward y.val, backward_mem y.property⟩
  left_inv x := Subtype.ext (backward_forward x.val)
  right_inv y := Subtype.ext (forward_backward y.val)
  continuous_toFun := by
    have hf : Continuous forward :=
      continuous_id.max (continuous_const.add (continuous_id.div_const 3))
    exact (hf.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have hb : Continuous backward :=
      continuous_id.min (continuous_const.mul (continuous_id.sub continuous_const))
    exact (hb.comp continuous_subtypeVal).subtype_mk _

theorem positiveCompression_fixed (x : Ioo (0 : ℝ) 2) (hx : 3 / 2 ≤ x.val) :
    (positiveCompression x).val = x.val := by
  change max x.val (1 + x.val / 3) = x.val
  exact max_eq_left (by linarith only [hx])

theorem positiveCompression_symm_fixed (y : Ioo (1 : ℝ) 2) (hy : 3 / 2 ≤ y.val) :
    (positiveCompression.symm y).val = y.val := by
  change min y.val (3 * (y.val - 1)) = y.val
  exact min_eq_left (by linarith only [hy])

end Bolza.PaperSkeleton.BersDraft.CutTopologyRadialCompression
