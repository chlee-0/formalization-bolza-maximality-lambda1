/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasSeamWindow
public import Bolza.ThetaFamily.DoubleAtlasSeamDistance

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasSeam

open scoped UpperHalfPlane
open Set Metric
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.Reflection ThetaFamily.ReflectionNormal
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasSeamDistance
open ThetaFamily.DoubleAtlasSeamWindow ThetaFamily.CuffCircle

/-- The left sheet is unchanged and the right sheet is reflected in the
unique active seam. Both formulas hold at seam points. -/
theorem seam_ball_chart (H : RightAngledHexagon) (i : Fin 3) (v : Piece H)
    (hv : v.val ∈ (H.line (seamIndex i)).carrier)
    (hv' : v.val ∈ strictOff H {seamIndex i}) :
    ∃ r > 0, ∃ e : ball (left H v) r ≃ᵢ ball v.val r,
      (∀ q : Piece H, ∀ hq : left H q ∈ ball (left H v) r,
        (e ⟨left H q, hq⟩).val = q.val) ∧
      (∀ q : Piece H, ∀ hq : right H q ∈ ball (left H v) r,
        (e ⟨right H q, hq⟩).val = reflect (H.line (seamIndex i)) q.val) ∧
      ∀ x ∈ ball (left H v) r, ∀ j, x ∉ range (cuffParam H j) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (strictOff_open H _) _ hv'
  let r := R / 3
  have hr : 0 < r := div_pos hR (by norm_num)
  have h₃ : ball v.val (3*r) ⊆ strictOff H {seamIndex i} := by
    rw [show 3*r = R by dsimp [r]; ring]
    exact hball
  have hs : ball v.val r ⊆ strictOff H {seamIndex i} :=
    (ball_subset_ball (by dsimp [r]; linarith)).trans hball
  let D : SeamWindow H i v r :=
    { dom := ball v.val r
      near := Subset.rfl
      left_mem := fun _ h => h
      reflect_mem := fun _ hz => reflect_mem_ball _ hv hz
      region_mem := fun _ hz h => mem_region_of_strictOff H {seamIndex i} (hs hz) (by
        intro j hj
        obtain rfl := mem_singleton_iff.mp hj
        exact h) }
  obtain ⟨e, he₁, he₂⟩ := seam_window_chart D hr hv (seam_cross_dist H i v hv h₃)
  refine ⟨r, hr, e, he₁, he₂, ?_⟩
  intro x hx j
  have hseam : left H v = right H v :=
    seam_identified H v (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨v.property, hv⟩⟩)
  have hcover : x ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ _
  have hnc (q : Piece H) (hq : q.val ∈ ball v.val r) :=
    no_cuff_of_strict H q (fun k => hs hq (cuffIndex k)
      (fun he => cuffIndex_ne_seamIndex k i (mem_singleton_iff.mp he))) j
  rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact (hnc q (left_near H v q hx)).1
  · exact (hnc q (right_near H v q hseam hx)).2

end Bolza.ThetaFamily.DoubleAtlasSeam
