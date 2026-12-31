/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThetaFamily.DoubleCuffs
import Bolza.ThetaFamily.CuffInjectivity

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasCuffCases

open scoped UpperHalfPlane
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Lines HyperbolicPolygons.Coordinates
open HyperbolicPants.Gluing HyperbolicPants.HexagonFaces HyperbolicPants.CuffPath
open ThetaFamily.DoubleAtlasGeometry ThetaFamily.DoubleCuffCoverage ThetaFamily.DoubleCuffs
open ThetaFamily.CuffCircle ThetaFamily.CuffInjectivity ThetaFamily.DoubleAtlasBall

private theorem cuff_or_seam (k : Fin 6) : (∃ i, k = cuffIndex i) ∨ (∃ i, k = seamIndex i) := by
  fin_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨2, rfl⟩

private theorem left_mem_cuff (H : RightAngledHexagon) (i : Fin 3) (v : Piece H)
    (hv : v.val ∈ H.side (cuffIndex i)) : left H v ∈ range (cuffParam H i) := by
  rw [cuffParam_range, cuff_range_pieces]
  exact Or.inl ⟨v, hv, rfl⟩

theorem cuff_interior_strict (H : RightAngledHexagon) (j : Fin 3)
    (v : Piece H) (hv : v.val ∈ H.side (cuffIndex j)) (hseam : v ∉ seamSet H) :
    v.val ∈ strictOff H {cuffIndex j} := by
  intro k hk
  have hle : form (coord v.val) (H.line k).outward ≤ 0 := mem_iInter.mp v.property k
  apply lt_of_le_of_ne hle
  intro he
  have hside : v.val ∈ H.side k := (mem_side_iff H k v.val).mpr ⟨v.property, he⟩
  rcases cuff_or_seam k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hij : i ≠ j := fun e => hk (mem_singleton_iff.mpr (congrArg cuffIndex e))
    exact disjoint_left.mp (cuffParam_disjoint H hij) (left_mem_cuff H i v hside) (left_mem_cuff H j v hv)
  · exact hseam (mem_iUnion.mpr ⟨i, hside⟩)

/-- Each point on the labelled cuff edge either has just that side active,
or is one of the two labelled seam feet. -/
theorem cuff_side_cases (H : RightAngledHexagon) (j : Fin 3) (v : Piece H)
    (hv : v.val ∈ H.side (cuffIndex j)) :
    v.val ∈ strictOff H {cuffIndex j} ∨ v = start H j ∨ v = finish H j := by
  by_cases hs : v ∈ seamSet H
  · obtain ⟨u, rfl⟩ := half_surj_side H j v hv
    rcases (half_mem_seam_iff H j u).mp hs with rfl | rfl
    · exact Or.inr (Or.inl (half H j).source)
    · exact Or.inr (Or.inr (half H j).target)
  · exact Or.inl (cuff_interior_strict H j v hv hs)

private theorem previous_index (j : Fin 3) : seamIndex (j - 1) + 1 = cuffIndex j := by
  fin_cases j <;> decide +kernel

/-- The start foot has the cuff and preceding seam as its active sides. -/
theorem start_foot_active (H : RightAngledHexagon) (j : Fin 3) :
    (start H j).val ∈ (H.line (seamIndex (j - 1))).carrier ∧
    (H.line (cuffIndex j)).Perpendicular (H.line (seamIndex (j - 1))) ∧
    (start H j).val ∈ strictOff H {seamIndex (j - 1), cuffIndex j} := by
  refine ⟨H.side_subset_line _ (start_mem_preceding H j), ?_, ?_⟩
  · rw [← previous_index j]
    exact (form_comm _ _).trans (H.right_angle _)
  · intro k hk
    have hk₀ : k ≠ cuffIndex j := fun h => hk (mem_insert_of_mem _ (mem_singleton_iff.mpr h))
    have hk₁ : k ≠ seamIndex (j - 1) := fun h => hk (mem_insert_iff.mpr (Or.inl h))
    have hnonincident : cuffIndex j ≠ k + 1 := by
      rw [← previous_index j]
      exact fun h => hk₁ (add_right_cancel h).symm
    exact H.strict_side k (cuffIndex j) hk₀.symm hnonincident

/-- The finish foot has the cuff and following seam as its active sides. -/
theorem finish_foot_active (H : RightAngledHexagon) (j : Fin 3) :
    (finish H j).val ∈ (H.line (seamIndex j)).carrier ∧
    (H.line (cuffIndex j)).Perpendicular (H.line (seamIndex j)) ∧
    (finish H j).val ∈ strictOff H {seamIndex j, cuffIndex j} := by
  refine ⟨H.side_subset_line _ (finish_mem_following H j), H.right_angle _, ?_⟩
  intro k hk
  have hk₀ : k ≠ cuffIndex j := fun h => hk (mem_insert_of_mem _ (mem_singleton_iff.mpr h))
  have hk₁ : k ≠ seamIndex j := fun h => hk (mem_insert_iff.mpr (Or.inl h))
  exact H.strict_side k (cuffIndex j + 1) hk₁.symm (fun h => hk₀ (add_right_cancel h).symm)

/-- Every point of the actual arclength circle has a representative in
one of the two labelled copies of the cuff edge. -/
theorem cuffParam_piece (H : RightAngledHexagon) (j : Fin 3)
    (s : AddCircle (period H j)) :
    ∃ (b : Bool) (v : Piece H),
      v.val ∈ H.side (cuffIndex j) ∧ cuffParam H j s = pieceInclusion H b v := by
  have h : cuffParam H j s ∈ range (cuffParam H j) := mem_range_self s
  rw [cuffParam_range, cuff_range_pieces] at h
  rcases h with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · exact ⟨false, v, hv, he.symm⟩
  · exact ⟨true, v, hv, he.symm⟩

end Bolza.ThetaFamily.DoubleAtlasCuffCases
