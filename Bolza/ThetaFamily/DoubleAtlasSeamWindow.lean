/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThetaFamily.ReflectionNormal

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasSeamWindow

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal ThetaFamily.DoubleAtlasBall

/-- Reflection through a line through the center preserves the ball. -/
theorem reflect_mem_ball (L : GeodesicLine) {v z : ℍ}
    (hv : v ∈ L.carrier) {r : ℝ} (hz : z ∈ ball v r) :
    reflect L z ∈ ball v r := by
  change dist (reflect L z) v < r
  rw [← reflect_fixed L hv, (reflect L).dist_eq]
  exact hz

/-- A window for unfolding across one seam. Its ambient domain can be a
disk at an interior seam point or a half-disk at an adjacent cuff. -/
structure SeamWindow (H : RightAngledHexagon) (i : Fin 3) (v : Piece H) (r : ℝ) where
  dom : Set ℍ
  near : dom ⊆ ball v.val r
  left_mem : ∀ q : Piece H, q.val ∈ ball v.val r → q.val ∈ dom
  reflect_mem : ∀ z ∈ dom, reflect (H.line (seamIndex i)) z ∈ dom
  region_mem : ∀ z ∈ dom, z ∈ (H.line (seamIndex i)).halfPlane → z ∈ region H

variable {H : RightAngledHexagon} {i : Fin 3} {v : Piece H} {r : ℝ}

private def leftPiece (D : SeamWindow H i v r) (z : D.dom)
    (h : z.val ∈ (H.line (seamIndex i)).halfPlane) : Piece H :=
  ⟨z.val, D.region_mem _ z.property h⟩

private def rightPiece (D : SeamWindow H i v r) (z : D.dom)
    (h : z.val ∉ (H.line (seamIndex i)).halfPlane) : Piece H :=
  ⟨reflect (H.line (seamIndex i)) z.val, D.region_mem _ (D.reflect_mem _ z.property) (by
    change form (coord (reflect (H.line (seamIndex i)) z.val)) (H.line (seamIndex i)).outward ≤ 0
    rw [reflect_form]
    exact neg_nonpos.mpr (le_of_lt (lt_of_not_ge h)))⟩

private def model (D : SeamWindow H i v r) (z : D.dom) : Pants H := by
  classical
  exact if h : z.val ∈ (H.line (seamIndex i)).halfPlane then left H (leftPiece D z h)
    else right H (rightPiece D z h)

private theorem model_left (D : SeamWindow H i v r) (q : Piece H)
    (hq : q.val ∈ ball v.val r) :
    model D ⟨q.val, D.left_mem q hq⟩ = left H q := by
  unfold model
  rw [dif_pos (mem_iInter.mp q.property (seamIndex i))] <;> rfl

private theorem model_right (D : SeamWindow H i v r) (q : Piece H)
    (hq : q.val ∈ ball v.val r) :
    model D ⟨reflect (H.line (seamIndex i)) q.val, D.reflect_mem _ (D.left_mem q hq)⟩ = right H q := by
  by_cases hs : reflect (H.line (seamIndex i)) q.val ∈ (H.line (seamIndex i)).halfPlane
  · have hz : form (coord q.val) (H.line (seamIndex i)).outward = 0 := by
      have hq' : form (coord q.val) (H.line (seamIndex i)).outward ≤ 0 := mem_iInter.mp q.property (seamIndex i)
      change form (coord (reflect (H.line (seamIndex i)) q.val)) (H.line (seamIndex i)).outward ≤ 0 at hs
      rw [reflect_form] at hs
      linarith
    have hfix := reflect_fixed (H.line (seamIndex i)) (show q.val ∈ (H.line (seamIndex i)).carrier from hz)
    have he : (⟨reflect (H.line (seamIndex i)) q.val, D.reflect_mem _ (D.left_mem q hq)⟩ : D.dom) =
        ⟨q.val, D.left_mem q hq⟩ :=
      Subtype.ext hfix
    rw [he, model_left D q hq]
    exact seam_identified H q (mem_iUnion.mpr
      ⟨i, (mem_side_iff H _ _).mpr ⟨q.property, hz⟩⟩)
  · unfold model
    rw [dif_neg hs]
    apply congrArg (right H)
    apply Subtype.ext
    exact reflect_involutive (H.line (seamIndex i)) q.val

private theorem model_representative (D : SeamWindow H i v r) (z : D.dom) :
    ∃ q : Piece H, q.val ∈ ball v.val r ∧
      ((model D z = left H q ∧ z.val = q.val) ∨
        (model D z = right H q ∧ z.val = reflect (H.line (seamIndex i)) q.val)) := by
  by_cases h : z.val ∈ (H.line (seamIndex i)).halfPlane
  · exact ⟨leftPiece D z h, D.near z.property,
      Or.inl ⟨by unfold model; rw [dif_pos h], rfl⟩⟩
  · exact ⟨rightPiece D z h, D.near (D.reflect_mem _ z.property),
      Or.inr ⟨by unfold model; rw [dif_neg h], (reflect_involutive (H.line (seamIndex i)) z.val).symm⟩⟩

private theorem model_isometry (D : SeamWindow H i v r)
    (hd : ∀ p q : Piece H, p.val ∈ ball v.val r → q.val ∈ ball v.val r →
      dist (left H p) (right H q) = dist p.val (reflect (H.line (seamIndex i)) q.val)) :
    Isometry (model D) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (model D x) (model D y) = dist x.val y.val
  obtain ⟨p, hp, hx⟩ := model_representative D x
  obtain ⟨q, hq, hy⟩ := model_representative D y
  rcases hx with ⟨hxp, hxc⟩ | ⟨hxp, hxc⟩ <;>
    rcases hy with ⟨hyq, hyc⟩ | ⟨hyq, hyc⟩
  · rw [hxp, hyq, hxc, hyc] <;> exact (left_isometry H).dist_eq p q
  · rw [hxp, hyq, hxc, hyc] <;> exact hd p q hp hq
  · rw [hxp, hyq, hxc, hyc] <;>
      exact (dist_comm _ _).trans ((hd q p hq hp).trans (dist_comm _ _))
  · rw [hxp, hyq, hxc, hyc] <;>
      exact ((right_isometry H).dist_eq p q).trans
        ((reflect (H.line (seamIndex i))).dist_eq p.val q.val).symm

theorem left_near (H : RightAngledHexagon) (p q : Piece H) {r : ℝ}
    (h : left H q ∈ ball (left H p) r) : q.val ∈ ball p.val r := by
  change dist (left H q) (left H p) < r at h
  rw [(left_isometry H).dist_eq q p] at h
  exact h

theorem right_near (H : RightAngledHexagon) (p q : Piece H) {r : ℝ}
    (hp : left H p = right H p) (h : right H q ∈ ball (left H p) r) :
    q.val ∈ ball p.val r := by
  change dist (right H q) (left H p) < r at h
  rw [hp, (right_isometry H).dist_eq q p] at h
  exact h

/-- The two reflected pieces give an actual chart on the pants ball. The
formulas are specified on the full portions of both pieces in that ball. -/
theorem seam_window_chart (D : SeamWindow H i v r) (hr : 0 < r)
    (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (hd : ∀ p q : Piece H, p.val ∈ ball v.val r → q.val ∈ ball v.val r →
      dist (left H p) (right H q) = dist p.val (reflect (H.line (seamIndex i)) q.val)) :
    ∃ e : ball (left H v) r ≃ᵢ D.dom,
      (∀ q : Piece H, ∀ hq : left H q ∈ ball (left H v) r, (e ⟨left H q, hq⟩).val = q.val) ∧
      ∀ q : Piece H, ∀ hq : right H q ∈ ball (left H v) r,
        (e ⟨right H q, hq⟩).val = reflect (H.line (seamIndex i)) q.val := by
  let f := model D
  have hf : Isometry f := model_isometry D hd
  have hseam : left H v = right H v :=
    seam_identified H v (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨v.property, hv⟩⟩)
  have hrange : range f = ball (left H v) r := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change dist (f z) (left H v) < r
      let c : D.dom := ⟨v.val, D.left_mem v (mem_ball_self hr)⟩
      have hc : f c = left H v := model_left D v (mem_ball_self hr)
      rw [← hc, hf.dist_eq z c]
      exact D.near z.property
    · intro hx
      have hcover : x ∈ range (left H) ∪ range (right H) := by
        rw [range_left_union_right]
        exact mem_univ _
      rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq := left_near H v q hx
        exact ⟨⟨q.val, D.left_mem q hq⟩, model_left D q hq⟩
      · have hq := right_near H v q hseam hx
        exact ⟨⟨reflect (H.line (seamIndex i)) q.val, D.reflect_mem _ (D.left_mem q hq)⟩,
          model_right D q hq⟩
  let e := isometryOfRange f hf hrange
  refine ⟨e.symm, ?_, ?_⟩
  · intro q hq
    have hnear := left_near H v q hq
    let z : D.dom := ⟨q.val, D.left_mem q hnear⟩
    have he : e z = ⟨left H q, hq⟩ := Subtype.ext (model_left D q hnear)
    rw [← he, e.symm_apply_apply]
  · intro q hq
    have hnear := right_near H v q hseam hq
    let z : D.dom := ⟨reflect (H.line (seamIndex i)) q.val, D.reflect_mem _ (D.left_mem q hnear)⟩
    have he : e z = ⟨right H q, hq⟩ := Subtype.ext (model_right D q hnear)
    rw [← he, e.symm_apply_apply]

end Bolza.ThetaFamily.DoubleAtlasSeamWindow
