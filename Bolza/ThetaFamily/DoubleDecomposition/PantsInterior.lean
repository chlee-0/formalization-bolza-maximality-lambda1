/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.PantsInterior

open scoped UpperHalfPlane
open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasGeometry
open ThinPartNativeHalfspaces ThinPartFanMeasure

variable (H : RightAngledHexagon)

/-- The cuffs in one pants copy, before the second gluing. -/
def pantsCuffs : Set (Pants H) := ⋃ i, range (cuffParam H i)

theorem pantsCuffs_closed : IsClosed (pantsCuffs H) := by
  apply isClosed_iUnion_of_finite
  intro i
  letI positivePeriod : Fact (0 < period H i) := ⟨period_pos H i⟩
  exact (isCompact_range (cuffParam_continuous H i)).isClosed

/-- The hexagon with just its cuff edges deleted. Seam interiors remain. -/
def strictCuffs : Set (Piece H) :=
  {p | ∀ i, form (coord p.val) (H.line (cuffIndex i)).outward < 0}

theorem piece_mem_pantsOpen (b : Bool) (p : Piece H) :
    pieceInclusion H b p ∈ (pantsCuffs H)ᶜ ↔ p ∈ strictCuffs H := by
  constructor
  · intro hp i
    have hle : form (coord p.val) (H.line (cuffIndex i)).outward ≤ 0 :=
      mem_iInter.mp p.property _
    refine lt_of_le_of_ne hle ?_
    intro he
    have hs : p.val ∈ H.side (cuffIndex i) :=
      (mem_side_iff H _ _).mpr ⟨p.property, he⟩
    apply hp
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [cuffParam_range, cuff_range_pieces]
    cases b
    · exact Or.inl ⟨p, hs, rfl⟩
    · exact Or.inr ⟨p, hs, rfl⟩
  · intro hp h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hnot := no_cuff_of_strict H p hp i
    cases b
    · exact hnot.1 hi
    · exact hnot.2 hi

theorem pantsOpen_pieces : (pantsCuffs H)ᶜ =
    left H '' strictCuffs H ∪ right H '' strictCuffs H := by
  ext p
  have hp : p ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ p
  constructor
  · intro h
    rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨q, (piece_mem_pantsOpen H false q).mp h, rfl⟩
    · exact Or.inr ⟨q, (piece_mem_pantsOpen H true q).mp h, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (piece_mem_pantsOpen H false q).mpr hq
    · exact (piece_mem_pantsOpen H true q).mpr hq

private def affinePath (p q : Piece H) : Path p q where
  toFun s := ⟨pathPoint p.val q.val s, spoke_subset_region H p.property q.property
    (by rw [spoke_eq_range]; exact mem_range_self s)⟩
  continuous_toFun := (pathPoint_continuous _ _).subtype_mk _
  source' := Subtype.ext (pathPoint_start _ _)
  target' := Subtype.ext (pathPoint_end _ _)

private theorem score_nonpos (p : Piece H) (i : Fin 3) :
    affineScore (H.line (cuffIndex i)) (coordinates p.val) ≤ 0 := by
  rw [score_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (mem_iInter.mp p.property _) (by positivity)

private theorem score_neg_of_strict (p : Piece H) (hp : p ∈ strictCuffs H) (i : Fin 3) :
    affineScore (H.line (cuffIndex i)) (coordinates p.val) < 0 := by
  rw [score_eq]
  exact mul_neg_of_neg_of_pos (hp i) (by positivity)

private theorem strict_of_score (p : Piece H)
    (h : ∀ i, affineScore (H.line (cuffIndex i)) (coordinates p.val) < 0) :
    p ∈ strictCuffs H := by
  intro i
  have hi := h i
  rw [score_eq] at hi
  exact neg_of_mul_neg_left hi (by positivity)

private theorem affinePath_strict {p q : Piece H} (hp : p ∈ strictCuffs H)
    (s : unitInterval) (hs : (s : ℝ) < 1) : affinePath H p q s ∈ strictCuffs H := by
  apply strict_of_score H
  intro i
  change affineScore _ (coordinates (pathPoint p.val q.val s)) < 0
  rw [coordinates_pathPoint, score_affine_two]
  exact add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hs) (score_neg_of_strict H p hp i))
    (mul_nonpos_of_nonneg_of_nonpos s.property.1 (score_nonpos H q i))

/-- A seam midpoint belongs to the open pants and to both closed pieces. -/
theorem exists_strict_seam : ∃ p ∈ strictCuffs H, p ∈ seamSet H := by
  let p : Piece H := ⟨H.vertex (seamIndex 0), vertex_mem_region H _⟩
  let q : Piece H := ⟨H.vertex (seamIndex 0 + 1), vertex_mem_region H _⟩
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let m := affinePath H p q u
  refine ⟨m, strict_of_score H m ?_, ?_⟩
  · intro i
    change affineScore _ (coordinates (pathPoint p.val q.val u)) < 0
    rw [coordinates_pathPoint, score_affine_two]
    have hcoeff : (u : ℝ) = 1 / 2 := rfl
    have h (j : Fin 6) (h₀ : j ≠ cuffIndex i) (h₁ : j ≠ cuffIndex i + 1) :
        affineScore (H.line (cuffIndex i)) (coordinates (H.vertex j)) < 0 := by
      rw [score_eq]
      exact mul_neg_of_neg_of_pos (H.strict_side _ _ h₀ h₁) (by positivity)
    have hcase :
        (seamIndex 0 ≠ cuffIndex i ∧ seamIndex 0 ≠ cuffIndex i + 1) ∨
        (seamIndex 0 + 1 ≠ cuffIndex i ∧ seamIndex 0 + 1 ≠ cuffIndex i + 1) := by
      fin_cases i <;> decide +kernel
    rw [hcoeff]
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (by norm_num) (h _ ha hb))
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (score_nonpos H q i))
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (score_nonpos H p i))
        (mul_neg_of_pos_of_neg (by norm_num) (h _ ha hb))
  · apply mem_iUnion.mpr
    refine ⟨0, ?_⟩
    change pathPoint p.val q.val u ∈ spoke p.val q.val
    rw [spoke_eq_range]
    exact mem_range_self u

theorem strictCuffs_connected : IsConnected (strictCuffs H) := by
  obtain ⟨p, hp, _⟩ := exists_strict_seam H
  apply IsPathConnected.isConnected
  refine ⟨p, hp, fun q hq => ⟨affinePath H p q, fun s => ?_⟩⟩
  rcases s.property.2.lt_or_eq with hs | hs
  · exact affinePath_strict H hp s hs
  · have he : s = 1 := Subtype.ext hs
    rw [he, Path.target]
    exact hq

theorem strictCuffs_dense : Dense (strictCuffs H) := by
  obtain ⟨p, hp, _⟩ := exists_strict_seam H
  intro q
  let γ := affinePath H p q
  have hA : γ.extend '' Ico (0 : ℝ) 1 ⊆ strictCuffs H := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    rw [γ.extend_apply hs']
    exact affinePath_strict H hp ⟨s, hs'⟩ hs.2
  apply closure_mono hA
  apply image_closure_subset_closure_image γ.continuous_extend
  refine ⟨1, ?_, γ.extend_one⟩
  rw [closure_Ico zero_ne_one]
  exact right_mem_Icc.mpr zero_le_one

theorem pantsOpen_connected : IsConnected (pantsCuffs H)ᶜ := by
  rw [pantsOpen_pieces]
  obtain ⟨p, hp, hs⟩ := exists_strict_seam H
  exact IsConnected.union ⟨left H p, ⟨p, hp, rfl⟩, ⟨p, hp, (seam_identified H p hs).symm⟩⟩
    ((strictCuffs_connected H).image _ (left_isometry H).continuous.continuousOn)
    ((strictCuffs_connected H).image _ (right_isometry H).continuous.continuousOn)

theorem pantsOpen_dense : Dense (pantsCuffs H)ᶜ := by
  intro q
  have hq : q ∈ range (left H) ∪ range (right H) := by
    rw [range_left_union_right]
    exact mem_univ q
  rw [pantsOpen_pieces]
  rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact closure_mono subset_union_left
      (image_closure_subset_closure_image (left_isometry H).continuous
        ⟨p, strictCuffs_dense H p, rfl⟩)
  · exact closure_mono subset_union_right
      (image_closure_subset_closure_image (right_isometry H).continuous
        ⟨p, strictCuffs_dense H p, rfl⟩)

end Bolza.ThetaFamily.DoubleDecomposition.PantsInterior
