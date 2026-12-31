/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Separating
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.SeparatingAdmissible

open Separating (factor not_sep_of_test)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open scoped BigOperators

/-- A certified separating test rules out the discarded absolute twists.
The two other cuff labels are the cyclic successors of the tested label. -/
theorem abs_twist_gt (p : Point) (hp : Admissible p) (i : Fin 3) {A e X Y M : ℝ}
    (hA : 0 < A) (hle : A ≤ p.lengths.val i / 2)
    (hX : Real.cosh (p.lengths.val (i + 1) / 2) ≤ X)
    (hY : Real.cosh (p.lengths.val (i + 2) / 2) ≤ Y)
    (hM : Real.cosh (p.lengths.val i / 2) ≤ M)
    (hTest : Real.cosh (A * e) ^ 2 * max (factor X Y (Real.cosh A)) (factor X Y M) ≤
      (1 + Real.cosh A) * Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2) :
    e < |p.ratios i| := by
  let c (j : Fin 3) := Real.cosh (p.lengths.val j / 2)
  let a := p.lengths.val i / 2
  let T := Real.cosh ((7537 / 1000 : ℝ) / 4)
  have hc : 0 < a := half_pos (p.lengths.property i)
  have hDisc : (∑ j, c j ^ 2) + 2 * c 0 * c 1 * c 2 - 1 =
    c i ^ 2 + c (i + 1) ^ 2 + c (i + 2) ^ 2 + 2 * c i * c (i + 1) * c (i + 2) - 1 := by
    simp only [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · change _ = c 1 ^ 2 + c 2 ^ 2 + c 0 ^ 2 + 2 * c 1 * c 2 * c 0 - 1
      ring
    · change _ = c 2 ^ 2 + c 0 ^ 2 + c 1 ^ 2 + 2 * c 2 * c 0 * c 1 - 1
      ring
  have hSep := hp.2.2.2.2.1 i
  change T ^ 2 * Real.sinh a ^ 2 <
    ((∑ j, c j ^ 2) + 2 * c 0 * c 1 * c 2 - 1) * Real.cosh (a * p.ratios i) ^ 2 at hSep
  rw [hDisc, ← Real.cosh_abs (a * p.ratios i), abs_mul, abs_of_pos hc] at hSep
  have hv := abs_le.mpr (hp.2.2.2.1 i)
  apply lt_of_not_ge
  intro hve
  exact not_sep_of_test hA hle (abs_nonneg _) hv hve (Real.cosh_pos _).le (Real.cosh_pos _).le
    hX hY hM hTest hSep

end Bolza.KYFiniteReplay.SeparatingAdmissible

#print axioms Bolza.KYFiniteReplay.SeparatingAdmissible.abs_twist_gt
