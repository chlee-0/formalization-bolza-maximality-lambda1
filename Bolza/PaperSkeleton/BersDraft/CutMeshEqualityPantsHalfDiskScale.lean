/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsReferenceHalf
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsReferenceHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfDiskScale

open Set Metric
open ThinPartFermi (Plane)
open HyperbolicPants.PlanarHalfDisk
open HyperbolicPants.RectangleOuterArc
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsReferenceHalf

private theorem upper_bounds (p : Upper) :
    (p.val.val.1 ∈ Icc (-1 : ℝ) 1) ∧ (p.val.val.2 ∈ Icc (0 : ℝ) 1) := by
  have h : ‖p.val.val‖ ≤ 1 := mem_closedBall_zero_iff.mp p.val.property
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at h
  exact ⟨h.1, p.property, h.2.2⟩

private theorem mem_disk_of_bounds (p : Plane) (hx : p.1 ∈ Icc (-1 : ℝ) 1)
    (hy : p.2 ∈ Icc (0 : ℝ) 1) : p ∈ closedBall (0 : Plane) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_le, abs_le]
  exact ⟨hx, le_trans (by norm_num) hy.1, hy.2⟩

private def rectToUpper (p : rectangle) : Upper := by
  have h : p.val.1 ∈ Icc (-3 : ℝ) 3 ∧ p.val.2 ∈ Icc (0 : ℝ) 3 := p.property
  let q : Plane := (p.val.1 / 3, p.val.2 / 3)
  have hx : q.1 ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [q]; linarith [h.1.1], by dsimp [q]; linarith [h.1.2]⟩
  have hy : q.2 ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [q]; linarith [h.2.1], by dsimp [q]; linarith [h.2.2]⟩
  exact ⟨⟨q, mem_disk_of_bounds q hx hy⟩, hy.1⟩

private def upperToRect (p : Upper) : rectangle := by
  have h := upper_bounds p
  refine ⟨(3 * p.val.val.1, 3 * p.val.val.2), ?_⟩
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
    ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- Positive scaling identifies the marked rectangle with the upper
half of the fixed disk in the product norm. -/
@[no_expose] def rectangleUpper : rectangle ≃ₜ Upper where
  toFun := rectToUpper
  invFun := upperToRect
  left_inv := fun p => Subtype.ext (Prod.ext (by dsimp [rectToUpper, upperToRect]; ring)
    (by dsimp [rectToUpper, upperToRect]; ring))
  right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext (by dsimp [rectToUpper, upperToRect]; ring)
    (by dsimp [rectToUpper, upperToRect]; ring)))
  continuous_toFun := by
    have hc : Continuous (fun p : rectangle => (p.val.1 / 3, p.val.2 / 3)) := by fun_prop
    exact (hc.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun p : Upper => (3 * p.val.val.1, 3 * p.val.val.2)) := by fun_prop
    exact hc.subtype_mk _

theorem rectangleUpper_val (p : rectangle) :
    (rectangleUpper p).val.val = (p.val.1 / 3, p.val.2 / 3) := by rfl

theorem upper_rectangle_val (p : Upper) :
    (rectangleUpper.symm p).val = (3 * p.val.val.1, 3 * p.val.val.2) := by rfl

theorem rectangle_rest_on_outer_rim (t : unitInterval) (p : rectangle)
    (hp : p.val = (rectangleArcs.rest t).val) :
    (rectangleUpper p).val.val ∈ sphere (0 : Plane) 1 := by
  have hr : p.val ∈ range outer := ⟨t, hp.symm⟩
  have hle := mem_closedBall_zero_iff.mp (rectangleUpper p).val.property
  have hlo : 1 ≤ ‖(rectangleUpper p).val.val‖ := by
    rw [rectangleUpper_val, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases (outer_range p.val).mp hr with ⟨hx, _⟩ | ⟨_, hy⟩
    · have hl : 1 ≤ |p.val.1 / 3| := by rcases hx with hx | hx <;> rw [hx] <;> norm_num
      exact hl.trans (le_max_left _ _)
    · have hr : 1 ≤ |p.val.2 / 3| := by rw [hy]; norm_num
      exact hr.trans (le_max_right _ _)
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle hlo)

/-- Reflect a closed upper half-disk across the attaching diameter. -/
@[no_expose] def upperLower : Upper ≃ₜ Lower where
  toFun p := ⟨⟨(p.val.val.1, -p.val.val.2), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_closedBall_zero_iff.mp p.val.property⟩,
    neg_nonpos.mpr p.property⟩
  invFun p := ⟨⟨(p.val.val.1, -p.val.val.2), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_closedBall_zero_iff.mp p.val.property⟩,
    neg_nonneg.mpr p.property⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (neg_neg _)))
  continuous_toFun := by
    have hc : Continuous (fun p : Upper => (p.val.val.1, -p.val.val.2)) := by fun_prop
    exact (hc.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun p : Lower => (p.val.val.1, -p.val.val.2)) := by fun_prop
    exact (hc.subtype_mk _).subtype_mk _

theorem upperLower_val (p : Upper) :
    (upperLower p).val.val = (p.val.val.1, -p.val.val.2) := by rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfDiskScale
