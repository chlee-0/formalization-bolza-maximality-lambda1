/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleAtlasPieceCriterion
public import Bolza.ThetaFamily.DoubleAtlasOffCuffPieces

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasPieceAssembly

open Set
open HyperbolicPolygons.Hexagon
open ThetaFamily.CuffCircle ThetaFamily.Double
open ThetaFamily.DoubleAtlasPieceChart ThetaFamily.DoubleAtlasPieceCriterion
open ThetaFamily.DoubleAtlasOffCuffPieces

/-- The cuff chart formulas and the verified off-cuff charts suffice for
the positive atlas on the actual double. -/
theorem mobiusAtlas_of_cuff_pieceCharts (H : RightAngledHexagon) (t : Fin 3 → ℝ)
    (hcuff : ∀ (j : Fin 3) (s : AddCircle (period H j)),
      ∃ A : PieceChart H t, incl H t false (cuffParam H j s) ∈ A.dom) :
    Nonempty (MobiusAtlas.MobiusAtlas.{0, 0} (Double H t)) := by
  apply mobiusAtlas_of_pieceCharts H t
  intro x
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  by_cases h : ∃ j, p ∈ range (cuffParam H j)
  · obtain ⟨j, s, rfl⟩ := h
    cases b
    · exact hcuff j s
    · have he : incl H t true (cuffParam H j s) = incl H t false (paired H t j s) :=
        (incl_eq_iff H t true false _ _).mpr (Or.inr ⟨by decide +kernel, j, s, rfl, rfl⟩)
      change ∃ A : PieceChart H t, incl H t true (cuffParam H j s) ∈ A.dom
      rw [he]
      exact hcuff j (Fold.fold (period H j) (t j) s)
  · exact off_cuff_pieceChart H t b p (fun i hi => h ⟨i, hi⟩)

end Bolza.ThetaFamily.DoubleAtlasPieceAssembly
