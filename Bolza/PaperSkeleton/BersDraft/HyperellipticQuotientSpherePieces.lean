/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasBall
public import Bolza.ThetaFamily.DoubleCuffCoverage
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpherePieces

open Set
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.DoubleAtlasBall ThetaFamily.CuffCircle ThetaFamily.DoubleCuffCoverage

variable (H : RightAngledHexagon)

/-- The boundary retains the six side labels, including the shared vertices. -/
def Boundary (p : Piece H) : Prop := ∃ i : Fin 6, p.val ∈ H.side i

theorem piece_eq_iff (a b : Bool) (p q : Piece H) :
    pieceInclusion H a p = pieceInclusion H b q ↔ p = q ∧ (a = b ∨ p ∈ seamSet H) := by
  cases a <;> cases b
  · exact ⟨fun h => ⟨(left_isometry H).injective h, Or.inl rfl⟩, fun h => congrArg _ h.1⟩
  · simpa [pieceInclusion] using left_eq_right_iff H p q
  · change right H p = left H q ↔ p = q ∧ (true = false ∨ p ∈ seamSet H)
    rw [eq_comm, left_eq_right_iff]
    constructor
    · rintro ⟨rfl, hq⟩
      exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, h | hp⟩
      · cases h
      · exact ⟨rfl, hp⟩
  · exact ⟨fun h => ⟨(right_isometry H).injective h, Or.inl rfl⟩, fun h => congrArg _ h.1⟩

/-- A point in either sheet lies on the given cuff precisely on its labelled side. -/
theorem piece_mem_cuff_iff (a : Bool) (p : Piece H) (i : Fin 3) :
    pieceInclusion H a p ∈ range (cuffParam H i) ↔ p.val ∈ H.side (cuffIndex i) := by
  rw [cuffParam_range, cuff_range_pieces]
  constructor
  · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
    · have hpq := (piece_eq_iff H false a q p).mp he
      exact hpq.1 ▸ hq
    · have hpq := (piece_eq_iff H true a q p).mp he
      exact hpq.1 ▸ hq
  · intro hp
    cases a
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

theorem boundary_iff (p : Piece H) :
    Boundary H p ↔ p ∈ seamSet H ∨ ∃ i : Fin 3, p.val ∈ H.side (cuffIndex i) := by
  have hlabels (i : Fin 6) :
      (∃ j : Fin 3, seamIndex j = i) ∨ (∃ j : Fin 3, cuffIndex j = i) := by
    fin_cases i
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
  constructor
  · rintro ⟨i, hi⟩
    rcases hlabels i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j, hi⟩)
    · exact Or.inr ⟨j, hi⟩
  · rintro (hs | ⟨i, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
      exact ⟨seamIndex i, hi⟩
    · exact ⟨cuffIndex i, hi⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSpherePieces
