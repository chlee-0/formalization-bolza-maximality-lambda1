/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.SeparatingWord
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.SeparatingFoldFormula

open Theta (Point)
open private sepTest halfLength c s disc from Bolza.PaperSkeleton.KYGlobal.ShortestMatching

/-- Read the normalized cuff inequality in the precise form used by the
finite replay. The second and third labels are taken cyclically. -/
theorem sepTest_of_cyclic_fold_bound (p : Point) (i : Fin 3)
    (h : Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 *
        Real.sinh (p.lengths.val i / 2) ^ 2 <
      FoldWord.disc (Real.cosh (p.lengths.val i / 2))
        (Real.cosh (p.lengths.val (i + 1) / 2))
        (Real.cosh (p.lengths.val (i + 2) / 2)) *
        Real.cosh (p.lengths.val i / 2 * p.ratios i) ^ 2) :
    sepTest p i := by
  have hd :
      FoldWord.disc (c p i) (c p (i + 1)) (c p (i + 2)) = disc p := by
    rw [FoldWord.disc, disc, Fin.sum_univ_three]
    fin_cases i
    · rfl
    · change c p 1 ^ 2 + c p 2 ^ 2 + c p 0 ^ 2 + 2 * c p 1 * c p 2 * c p 0 - 1 = _
      ring
    · change c p 2 ^ 2 + c p 0 ^ 2 + c p 1 ^ 2 + 2 * c p 2 * c p 0 * c p 1 - 1 = _
      ring
  have hh : Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * s p i ^ 2 <
      FoldWord.disc (c p i) (c p (i + 1)) (c p (i + 2)) *
        Real.cosh (halfLength p i * p.ratios i) ^ 2 := h
  rw [hd] at hh
  exact hh

end Bolza.PaperSkeleton.KYGlobal.SeparatingFoldFormula

#print axioms Bolza.PaperSkeleton.KYGlobal.SeparatingFoldFormula.sepTest_of_cyclic_fold_bound
