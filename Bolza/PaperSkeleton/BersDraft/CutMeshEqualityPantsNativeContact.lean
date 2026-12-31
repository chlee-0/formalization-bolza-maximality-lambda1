/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildRotation
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeContact

open Set
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartTriangleSquare
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeMidpoint
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open HyperellipticMidpoint
open scoped UpperHalfPlane

inductive Contact (S T : NativeTriangle) : Prop
  | empty (trace : S.region ∩ T.region = ∅)
  | vertex (w : ℍ) (trace : S.region ∩ T.region = {w})
      (left : w ∈ vertexSet S) (right : w ∈ vertexSet T)
  | edge (p q : ℍ) (trace : S.region ∩ T.region = spoke p q)
      (left : s(p, q) ∈ triangleEdges S) (right : s(p, q) ∈ triangleEdges T)

theorem Contact.symm {S T : NativeTriangle} (h : Contact S T) : Contact T S := by
  rcases h with h | ⟨w, h, hl, hr⟩ | ⟨p, q, h, hl, hr⟩
  · exact .empty (by rw [inter_comm, h])
  · exact .vertex w (by rw [inter_comm, h]) hr hl
  · exact .edge p q (by rw [inter_comm, h]) hr hl

theorem Contact.rotate_right {S T : NativeTriangle} (h : Contact S (rotate T)) : Contact S T := by
  rcases h with h | ⟨w, h, hl, hr⟩ | ⟨p, q, h, hl, hr⟩
  · exact .empty (by rwa [rotate_region] at h)
  · exact .vertex w (by rwa [rotate_region] at h) hl (by rwa [rotate_vertices] at hr)
  · exact .edge p q (by rwa [rotate_region] at h) hl (by rwa [rotate_edges] at hr)

theorem inter_of_separation (S T : NativeTriangle) (H : Height)
    (hs : ∀ w ∈ S.region, H.value w ≤ 0) (ht : ∀ w ∈ T.region, 0 ≤ H.value w) :
    S.region ∩ T.region = (S.region ∩ H.zeroSet) ∩ (T.region ∩ H.zeroSet) := by
  ext w
  exact ⟨fun ⟨hw, hw'⟩ => ⟨⟨hw, le_antisymm (hs w hw) (ht w hw')⟩,
    ⟨hw', le_antisymm (hs w hw) (ht w hw')⟩⟩, fun ⟨hw, hw'⟩ => ⟨hw.1, hw'.1⟩⟩

private theorem corner_cut_height (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) :
    ∃ H : Height, H.value T.x = -1 ∧ 0 < H.value T.y ∧ 0 < H.value T.z ∧
      H.value (midpoint T.x T.y) = 0 ∧ 0 < H.value (midpoint T.y T.z) ∧
      H.value (midpoint T.x T.z) = 0 := by
  obtain ⟨a, ha, ha', hxy⟩ := midpoint_affine T.x T.y
  obtain ⟨c, hc, hc', hxz⟩ := midpoint_affine T.x T.z
  let H := height T (-1) ((1 - a) / a) ((1 - c) / c)
  obtain ⟨hx, hy, hz⟩ := height_vertices T h (-1) ((1 - a) / a) ((1 - c) / c)
  change H.value T.x = -1 at hx
  change H.value T.y = (1 - a) / a at hy
  change H.value T.z = (1 - c) / c at hz
  have hy' : 0 < H.value T.y := by rw [hy]; exact div_pos (sub_pos.mpr ha') ha
  have hz' : 0 < H.value T.z := by rw [hz]; exact div_pos (sub_pos.mpr hc') hc
  obtain ⟨b, hb, hb', hbval⟩ := height_midpoint H T.y T.z
  refine ⟨H, hx, hy', hz', ?_, ?_, ?_⟩
  · rw [height_spoke (H := H) hxy, hx, hy]
    field_simp [ha.ne'] <;> ring
  · rw [hbval]
    exact add_pos (mul_pos (sub_pos.mpr hb') hy') (mul_pos hb hz')
  · rw [height_spoke (H := H) hxz, hx, hz]
    field_simp [hc.ne'] <;> ring

theorem corner_child_contacts (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) :
    Contact (T.child 0) (T.child 1) ∧ Contact (T.child 0) (T.child 2) ∧
      Contact (T.child 0) (T.child 3) := by
  obtain ⟨H, hx, hy, hz, ha, hb, hc⟩ := corner_cut_height T h
  let G := H.negated
  have hGx : 0 < G.value T.x := by change 0 < -H.value T.x; rw [hx]; norm_num
  have hGa : G.value (midpoint T.x T.y) = 0 := by change -H.value _ = 0; rw [ha, neg_zero]
  have hGc : G.value (midpoint T.x T.z) = 0 := by change -H.value _ = 0; rw [hc, neg_zero]
  have hG : G.zeroSet = H.zeroSet := by
    ext w
    change -H.value w = 0 ↔ H.value w = 0
    exact neg_eq_zero
  have hleft : ∀ w ∈ (T.child 0).region, H.value w ≤ 0 := by
    intro w hw
    exact neg_nonneg.mp (triangle_height_nonneg (T.child 0) G hGx.le hGa.ge hGc.ge w hw)
  have hcut : (T.child 0).region ∩ H.zeroSet = spoke (midpoint T.x T.y) (midpoint T.x T.z) := by
    have he := triangle_zero_side (rotate (T.child 0)) G hGa hGc hGx
    rwa [rotate_region, hG] at he
  have h₁ := inter_of_separation (T.child 0) (T.child 1) H hleft
    (triangle_height_nonneg (T.child 1) H hy.le hb.le ha.ge)
  have h₂ := inter_of_separation (T.child 0) (T.child 2) H hleft
    (triangle_height_nonneg (T.child 2) H hz.le hc.ge hb.le)
  have h₃ := inter_of_separation (T.child 0) (T.child 3) H hleft
    (triangle_height_nonneg (T.child 3) H ha.ge hb.le hc.ge)
  have h₁cut := triangle_zero_first (rotate (rotate (T.child 1))) H ha hy hb
  have h₂cut := triangle_zero_first (rotate (T.child 2)) H hc hb hz
  have h₃cut : (T.child 3).region ∩ H.zeroSet =
      spoke (midpoint T.x T.z) (midpoint T.x T.y) := by
    have he := triangle_zero_side (rotate (rotate (T.child 3))) H hc ha hb
    rw [rotate_region, rotate_region] at he
    exact he
  rw [rotate_region, rotate_region] at h₁cut
  rw [rotate_region] at h₂cut
  refine ⟨.vertex (midpoint T.x T.y) ?_ (by simp [vertexSet, NativeTriangle.child])
      (by simp [vertexSet, NativeTriangle.child]),
    .vertex (midpoint T.x T.z) ?_ (by simp [vertexSet, NativeTriangle.child])
      (by simp [vertexSet, NativeTriangle.child]),
    .edge (midpoint T.x T.y) (midpoint T.x T.z) ?_
      (mem_insert_of_mem _ (mem_insert _ _)) ?_⟩
  · rw [h₁, hcut, h₁cut]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr (spoke_left _ _))
  · rw [h₂, hcut, h₂cut]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr (spoke_right _ _))
  · rw [h₃, hcut, h₃cut, spoke_symm (midpoint T.x T.z) _, inter_self]
  · rw [Sym2.eq_swap (a := midpoint T.x T.y) (b := midpoint T.x T.z)]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

/-- The four actual midpoint children meet face to face. -/
theorem children_contact (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) : Contact (T.child i) (T.child j) := by
  obtain ⟨h01, h02, h03⟩ := corner_child_contacts T h
  obtain ⟨h12, _, h13⟩ := corner_child_contacts (rotate T) (by rwa [rotate_det])
  rw [rotate_child_zero, rotate_child_one] at h12
  rw [rotate_child_zero, rotate_child_three] at h13
  have h13' := h13.rotate_right
  have h23 := (corner_child_contacts (rotate (rotate T)) (by rwa [rotate_det, rotate_det])).2.2
  rw [rotate_child_zero, rotate_child_one, rotate_child_three, rotate_child_three] at h23
  have h23' := h23.rotate_right.rotate_right
  rcases child_index_cases i with rfl | rfl | rfl | rfl <;>
    rcases child_index_cases j with rfl | rfl | rfl | rfl <;> first
    | exact (hij rfl).elim
    | exact h01
    | exact h02
    | exact h03
    | exact h12
    | exact h13'
    | exact h23'
    | exact h01.symm
    | exact h02.symm
    | exact h03.symm
    | exact h12.symm
    | exact h13'.symm
    | exact h23'.symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeContact
