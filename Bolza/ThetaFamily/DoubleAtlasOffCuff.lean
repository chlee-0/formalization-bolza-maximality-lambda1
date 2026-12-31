/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasInterior
public import Bolza.ThetaFamily.DoubleAtlasSeam
public import Bolza.ThetaFamily.DoubleAtlasEmbedding

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasOffCuff

open scoped UpperHalfPlane
open Set Metric Topology
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces
open ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage ThetaFamily.Double
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleAtlasBall
open ThetaFamily.DoubleAtlasInterior ThetaFamily.DoubleAtlasSeam ThetaFamily.DoubleAtlasEmbedding

private theorem cuff_or_seam (j : Fin 6) :
    (∃ i, j = cuffIndex i) ∨ (∃ i, j = seamIndex i) := by
  fin_cases j
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨2, rfl⟩

private theorem seam_vertices (i j : Fin 3) :
    i ≠ j → seamIndex i ≠ seamIndex j + 1 ∧ seamIndex i + 1 ≠ seamIndex j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem other_seam_strict (H : RightAngledHexagon) {i j : Fin 3}
    (hij : i ≠ j) {z : ℍ} (hz : z ∈ H.side (seamIndex i)) :
    form (coord z) (H.line (seamIndex j)).outward < 0 := by
  let L := H.line (seamIndex j)
  have h₀ := H.strict_side (seamIndex j) (seamIndex i)
    (fun h => hij (seamIndex_injective h)) (seam_vertices i j hij).1
  have h₁ := H.strict_side (seamIndex j) (seamIndex i + 1)
    (seam_vertices i j hij).2 (fun h => hij (seamIndex_injective (add_right_cancel h)))
  obtain ⟨u, hu, hu', he⟩ := hz
  have h₀' : affineScore L (ThinPartNativeHalfspaces.coordinates (H.vertex (seamIndex i))) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos h₀ (by positivity)
  have h₁' : affineScore L (ThinPartNativeHalfspaces.coordinates (H.vertex (seamIndex i + 1))) < 0 := by
    rw [score_eq]
    exact mul_neg_of_neg_of_pos h₁ (by positivity)
  have hs : affineScore L (ThinPartNativeHalfspaces.coordinates z) < 0 := by
    rw [he, score_affine_two]
    rcases eq_or_lt_of_le hu with h | h
    · simpa [← h] using h₀'
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') h₀'.le)
        (mul_neg_of_pos_of_neg h h₁')
  rw [score_eq] at hs
  exact neg_of_mul_neg_left hs (show 0 ≤ 2 * z.im by positivity)

private theorem cuff_strict (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    (hc : ∀ i, pieceInclusion H b p ∉ range (cuffParam H i)) (i : Fin 3) :
    form (coord p.val) (H.line (cuffIndex i)).outward < 0 := by
  have hle : form (coord p.val) (H.line (cuffIndex i)).outward ≤ 0 :=
    mem_iInter.mp p.property _
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · have hp := (mem_side_iff H (cuffIndex i) p.val).mpr ⟨p.property, h⟩
    apply False.elim
    apply hc i
    rw [cuffParam_range, cuff_range_pieces]
    cases b
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

theorem active_classification (H : RightAngledHexagon) (b : Bool) (p : Piece H)
    (hc : ∀ i, pieceInclusion H b p ∉ range (cuffParam H i)) :
    p.val ∈ strictOff H ∅ ∨
      ∃ i, p.val ∈ (H.line (seamIndex i)).carrier ∧ p.val ∈ strictOff H {seamIndex i} := by
  classical
  by_cases h : ∃ i, p.val ∈ (H.line (seamIndex i)).carrier
  · obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, hi, fun j hj => ?_⟩
    rcases cuff_or_seam j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact cuff_strict H b p hc k
    · exact other_seam_strict H (fun he => hj (mem_singleton_iff.mpr (congrArg seamIndex he.symm)))
        ((mem_side_iff H _ _).mpr ⟨p.property, hi⟩)
  · refine Or.inl (fun j _ => ?_)
    rcases cuff_or_seam j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact cuff_strict H b p hc i
    · exact lt_of_le_of_ne (mem_iInter.mp p.property (seamIndex i))
        (fun he => h ⟨i, he⟩)

/-- Every point of the pants away from the three cuffs has an actual
hyperbolic ball chart. The proof covers both hexagon interiors and seams. -/
theorem pants_ball_off_cuffs (H : RightAngledHexagon) (p : Pants H)
    (hp : ∀ i, p ∉ range (cuffParam H i)) :
    ∃ (z : ℍ) (r : ℝ), 0 < r ∧
      Nonempty (ball p r ≃ᵢ ball z r) ∧ ∀ x ∈ ball p r, ∀ i, x ∉ range (cuffParam H i) := by
  have hrep : ∃ (b : Bool) (q : Piece H), p = pieceInclusion H b q := by
    have h : p ∈ range (left H) ∪ range (right H) := by
      rw [range_left_union_right]
      exact mem_univ _
    rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨false, q, rfl⟩
    · exact ⟨true, q, rfl⟩
  obtain ⟨b, q, rfl⟩ := hrep
  rcases active_classification H b q hp with h | ⟨i, hi, hs⟩
  · obtain ⟨r, hr, e, _, hn⟩ := interior_ball_chart H b q h
    exact ⟨_, r, hr, ⟨e⟩, hn⟩
  · obtain ⟨r, hr, e, _, _, hn⟩ := seam_ball_chart H i q hi hs
    have he : pieceInclusion H b q = left H q := by
      cases b
      · rfl
      · exact (seam_identified H q
          (mem_iUnion.mpr ⟨i, (mem_side_iff H _ _).mpr ⟨q.property, hi⟩⟩)).symm
    rw [he]
    exact ⟨_, r, hr, ⟨e⟩, hn⟩

/-- The off-cuff double chart comes with the equality of native hyperbolic
distance and pants distance on its entire source ball. -/
theorem double_chart_off_cuffs (H : RightAngledHexagon) (t : Fin 3 → ℝ) (b : Bool)
    (p : Pants H) (hp : ∀ i, p ∉ range (cuffParam H i)) :
    ∃ r > 0, ∃ chart : incl H t b '' ball p r → ℍ,
      IsOpen (incl H t b '' ball p r) ∧ IsOpenEmbedding chart ∧
      incl H t b p ∈ incl H t b '' ball p r ∧
      ∃ h : ball p r ≃ₜ (incl H t b '' ball p r),
        (∀ x, (h x).val = incl H t b x.val) ∧
        ∀ x y, dist (chart (h x)) (chart (h y)) = dist x y := by
  obtain ⟨z, r, hr, ⟨e⟩, hn⟩ := pants_ball_off_cuffs H p hp
  obtain ⟨chart, ho, he, hc, h, hh, hchart⟩ := chart_of_ball_isometry H t b p z r hr e hn
  exact ⟨r, hr, chart, ho, he, hc, h, hh, fun x y => by
    rw [hchart, hchart]
    exact e.dist_eq x y⟩

end Bolza.ThetaFamily.DoubleAtlasOffCuff
