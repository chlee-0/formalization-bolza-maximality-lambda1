/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementHeight
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSupportingEdge

open Set
open ThinPartTriangleSquare
open HyperellipticMidpoint
open CutMeshEqualityPantsNativeMidpoint CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshExistRefinementHeight
open scoped UpperHalfPlane

private theorem midpoint_height (u v : ℍ) (d : ℝ) (p q : ℍ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      height u v d (midpoint p q) = (1 - t) * height u v d p + t * height u v d q := by
  obtain ⟨t, ht, ht', he⟩ := midpoint_affine p q
  exact ⟨t, ht, ht', height_segment_formula u v d he⟩

private theorem midpoint_height_nonneg {u v p q : ℍ} {d : ℝ}
    (hp : 0 ≤ height u v d p) (hq : 0 ≤ height u v d q) :
    0 ≤ height u v d (midpoint p q) := by
  obtain ⟨t, ht, ht', he⟩ := midpoint_height u v d p q
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) hp) (mul_nonneg ht.le hq)

private theorem midpoint_height_zero_iff {u v p q : ℍ} {d : ℝ}
    (hp : 0 ≤ height u v d p) (hq : 0 ≤ height u v d q) :
    height u v d (midpoint p q) = 0 ↔ height u v d p = 0 ∧ height u v d q = 0 := by
  obtain ⟨t, ht, ht', he⟩ := midpoint_height u v d p q
  rw [he]
  have h₀ := mul_nonneg (sub_nonneg.mpr ht'.le) hp
  have h₁ := mul_nonneg ht.le hq
  constructor
  · intro h
    have h₀' : (1 - t) * height u v d p = 0 := by linarith only [h, h₀, h₁]
    have h₁' : t * height u v d q = 0 := by linarith only [h, h₀, h₁]
    exact ⟨(mul_eq_zero.mp h₀').resolve_left (sub_pos.mpr ht').ne',
      (mul_eq_zero.mp h₁').resolve_left ht.ne'⟩
  · rintro ⟨h₀', h₁'⟩
    rw [h₀', h₁', mul_zero, mul_zero, add_zero]

/-- The height is nonnegative at the vertices and its zero line does not
contain the whole triangle. -/
def Supports (f : ℍ → ℝ) (T : NativeTriangle) : Prop :=
  0 ≤ f T.x ∧ 0 ≤ f T.y ∧ 0 ≤ f T.z ∧
    ¬ (f T.x = 0 ∧ f T.y = 0 ∧ f T.z = 0)

theorem supports_child {T : NativeTriangle} {u v : ℍ} {d : ℝ}
    (h : Supports (height u v d) T) (i : Fin 4) :
    Supports (height u v d) (T.child i) := by
  obtain ⟨hx, hy, hz, hne⟩ := h
  have ha := midpoint_height_nonneg hx hy
  have hb := midpoint_height_nonneg hy hz
  have hc := midpoint_height_nonneg hx hz
  have za := midpoint_height_zero_iff hx hy
  have zb := midpoint_height_zero_iff hy hz
  have zc := midpoint_height_zero_iff hx hz
  fin_cases i
  · exact ⟨hx, ha, hc, fun ⟨hx', ha', hc'⟩ => hne ⟨hx', (za.mp ha').2, (zc.mp hc').2⟩⟩
  · exact ⟨hy, hb, ha, fun ⟨hy', hb', ha'⟩ => hne ⟨(za.mp ha').1, hy', (zb.mp hb').2⟩⟩
  · exact ⟨hz, hc, hb, fun ⟨hz', hc', hb'⟩ => hne ⟨(zc.mp hc').1, (zb.mp hb').1, hz'⟩⟩
  · exact ⟨ha, hb, hc, fun ⟨ha', hb', _⟩ => hne ⟨(za.mp ha').1, (za.mp ha').2, (zb.mp hb').2⟩⟩

theorem zero_of_pair_eq {f : ℍ → ℝ} {p q a b : ℍ}
    (ha : f a = 0) (hb : f b = 0) (h : s(a,b) = s(p,q)) : f p = 0 ∧ f q = 0 := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩

private theorem edge_ancestry_left {T : NativeTriangle} {u v a b p q : ℍ} {d : ℝ}
    (ha : height u v d a = 0) (hb : height u v d b = 0)
    (hp : 0 ≤ height u v d p) (hq : 0 ≤ height u v d q)
    (he : s(p,q) ∈ triangleEdges T) (heq : s(a,b) = s(p, midpoint p q)) :
    ∃ p q, s(p,q) ∈ triangleEdges T ∧ height u v d p = 0 ∧ height u v d q = 0 ∧
      s(a,b) ∈ edgePairs 1 p q := by
  obtain ⟨h₀, hm⟩ := zero_of_pair_eq ha hb heq
  exact ⟨p, q, he, h₀, ((midpoint_height_zero_iff hp hq).mp hm).2, Or.inl (mem_singleton_iff.mpr heq)⟩

private theorem edge_ancestry_right {T : NativeTriangle} {u v a b p q : ℍ} {d : ℝ}
    (ha : height u v d a = 0) (hb : height u v d b = 0)
    (hp : 0 ≤ height u v d p) (hq : 0 ≤ height u v d q)
    (he : s(p,q) ∈ triangleEdges T) (heq : s(a,b) = s(midpoint p q, q)) :
    ∃ p q, s(p,q) ∈ triangleEdges T ∧ height u v d p = 0 ∧ height u v d q = 0 ∧
      s(a,b) ∈ edgePairs 1 p q := by
  obtain ⟨hm, h₀⟩ := zero_of_pair_eq ha hb heq
  exact ⟨p, q, he, ((midpoint_height_zero_iff hp hq).mp hm).1, h₀, Or.inr (mem_singleton_iff.mpr heq)⟩

/-- Any child edge lying on the supporting line is one of the two halves
of a parent edge on that same line. -/
theorem child_supporting_edge {T : NativeTriangle} {u v a b : ℍ} {d : ℝ}
    (h : Supports (height u v d) T) (i : Fin 4)
    (he : s(a,b) ∈ triangleEdges (T.child i))
    (ha : height u v d a = 0) (hb : height u v d b = 0) :
    ∃ p q, s(p,q) ∈ triangleEdges T ∧ height u v d p = 0 ∧ height u v d q = 0 ∧
      s(a,b) ∈ edgePairs 1 p q := by
  obtain ⟨x,y,z⟩ := T
  obtain ⟨hx, hy, hz, hne⟩ := h
  let T : NativeTriangle := ⟨x,y,z⟩
  have hxy : s(x,y) ∈ triangleEdges T := mem_insert _ _
  have hyz : s(y,z) ∈ triangleEdges T := mem_insert_of_mem _ (mem_insert _ _)
  have hzx : s(z,x) ∈ triangleEdges T := mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
  have za := midpoint_height_zero_iff hx hy
  have zb := midpoint_height_zero_iff hy hz
  have zc := midpoint_height_zero_iff hx hz
  have hab (h₀ : s(a,b) = s(midpoint x y, midpoint y z)) : False := by
    obtain ⟨h₁, h₂⟩ := zero_of_pair_eq ha hb h₀
    exact hne ⟨(za.mp h₁).1, (za.mp h₁).2, (zb.mp h₂).2⟩
  have hac (h₀ : s(a,b) = s(midpoint x y, midpoint x z)) : False := by
    obtain ⟨h₁, h₂⟩ := zero_of_pair_eq ha hb h₀
    exact hne ⟨(za.mp h₁).1, (za.mp h₁).2, (zc.mp h₂).2⟩
  have hbc (h₀ : s(a,b) = s(midpoint y z, midpoint x z)) : False := by
    obtain ⟨h₁, h₂⟩ := zero_of_pair_eq ha hb h₀
    exact hne ⟨(zc.mp h₂).1, (zb.mp h₁).1, (zb.mp h₁).2⟩
  fin_cases i
  · change s(a,b) ∈ ({s(x,midpoint x y), s(midpoint x y,midpoint x z), s(midpoint x z,x)} : Set (Sym2 ℍ)) at he
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using he :
      s(a,b) = s(x,midpoint x y) ∨ s(a,b) = s(midpoint x y,midpoint x z) ∨
        s(a,b) = s(midpoint x z,x)) with e | e | e
    · exact edge_ancestry_left ha hb hx hy hxy e
    · exact (hac e).elim
    · exact edge_ancestry_right ha hb hz hx hzx (e.trans (congrArg (fun w => s(w,x)) (midpoint_comm x z)))
  · change s(a,b) ∈ ({s(y,midpoint y z), s(midpoint y z,midpoint x y), s(midpoint x y,y)} : Set (Sym2 ℍ)) at he
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using he :
      s(a,b) = s(y,midpoint y z) ∨ s(a,b) = s(midpoint y z,midpoint x y) ∨
        s(a,b) = s(midpoint x y,y)) with e | e | e
    · exact edge_ancestry_left ha hb hy hz hyz e
    · exact (hab (e.trans (Sym2.eq_swap (a := midpoint y z) (b := midpoint x y)))).elim
    · exact edge_ancestry_right ha hb hx hy hxy e
  · change s(a,b) ∈ ({s(z,midpoint x z), s(midpoint x z,midpoint y z), s(midpoint y z,z)} : Set (Sym2 ℍ)) at he
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using he :
      s(a,b) = s(z,midpoint x z) ∨ s(a,b) = s(midpoint x z,midpoint y z) ∨
        s(a,b) = s(midpoint y z,z)) with e | e | e
    · exact edge_ancestry_left ha hb hz hx hzx (e.trans (congrArg (fun w => s(z,w)) (midpoint_comm x z)))
    · exact (hbc (e.trans (Sym2.eq_swap (a := midpoint x z) (b := midpoint y z)))).elim
    · exact edge_ancestry_right ha hb hy hz hyz e
  · change s(a,b) ∈ ({s(midpoint x y,midpoint y z), s(midpoint y z,midpoint x z),
      s(midpoint x z,midpoint x y)} : Set (Sym2 ℍ)) at he
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using he :
      s(a,b) = s(midpoint x y,midpoint y z) ∨ s(a,b) = s(midpoint y z,midpoint x z) ∨
        s(a,b) = s(midpoint x z,midpoint x y)) with e | e | e
    · exact (hab e).elim
    · exact (hbc e).elim
    · exact (hac (e.trans (Sym2.eq_swap (a := midpoint x z) (b := midpoint x y)))).elim

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSupportingEdge
