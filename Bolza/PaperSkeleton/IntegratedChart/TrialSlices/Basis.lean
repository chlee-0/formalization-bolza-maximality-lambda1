/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Extension

/-! Complex basis jets in the exact order and normalization of TrialRows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Basis

open Reference Extension
open TrialRows (Piece)
open KYFiniteReplay.Analytic (Basis)
open private φ oddMode from Bolza.PaperSkeleton.IntegratedChart.TrialRows

def CB : Basis → Piece → ℂ → ℂ → CJ
  | .inl i, s, r, v => ![((E 0 1 s r v).sub (E 0 2 s r v)).sc (1 / 2), ((((E 0 0 s r v).sc 2).sub (E 0 1 s r v)).sub (E 0 2 s r v)).sc (1 / 4), E 1 0 s r v, E 1 1 s r v, E 1 2 s r v] i
  | .inr i, s, r, v => (E 2 i s r v).sc (1 / 4)
theorem CB_real (b : Basis) (s : Piece) (x : ℝ × ℝ) : CB b s x.1 x.2 = CJ.of (TrialRows.basisJet s x b) := by
  have e (k i) : E k i s x.1 x.2 = CJ.of (F9 k i s x) := E_real k i s x
  rcases b with i | i
  · fin_cases i
    · change CJ.sc _ (CJ.sub _ _) = CJ.of ((1 / 2 : ℝ) • (φ 1 s x - φ 2 s x)); rw [e, e, CJ.of_sc, CJ.of_sub]; rfl
    · change CJ.sc _ (CJ.sub (CJ.sub (CJ.sc _ _) _) _) = CJ.of ((1 / 4 : ℝ) • ((2 : ℝ) • φ 0 s x - φ 1 s x - φ 2 s x)); rw [e, e, e, CJ.of_sc, CJ.of_sub, CJ.of_sub, CJ.of_sc]; rfl
    · exact e 1 0
    · exact e 1 1
    · exact e 1 2
  · change CJ.sc _ (E 2 i s x.1 x.2) = CJ.of ((1 / 4 : ℝ) • oddMode i s x); rw [e, CJ.of_sc]; rfl
theorem CB_an (b : Basis) (s : Piece) {r v : ℂ → ℂ} {w : ℂ} (h : ∀ k i, CJ.An (fun t => E k i s (r t) (v t)) w) : CJ.An (fun t => CB b s (r t) (v t)) w := by
  rcases b with i | i
  · fin_cases i
    · exact ((h 0 1).sub (h 0 2)).sc _
    · exact ((((h 0 0).sc _).sub (h 0 1)).sub (h 0 2)).sc _
    · exact h 1 0
    · exact h 1 1
    · exact h 1 2
  · exact (h 2 i).sc _
theorem CB_co (b : Basis) (s : Piece) : CJ.Co fun x => CB b s x.1 x.2 := by
  rcases b with i | i
  · fin_cases i
    · exact ((E_co 0 1 s).sub (E_co 0 2 s)).sc _
    · exact ((((E_co 0 0 s).sc _).sub (E_co 0 1 s)).sub (E_co 0 2 s)).sc _
    · exact E_co 1 0 s
    · exact E_co 1 1 s
    · exact E_co 1 2 s
  · exact (E_co 2 i s).sc _
/-- bounds of the basis from the bounds of the nine functions -/
def bB (t : Fin 3 → ℝ × ℝ × ℝ) : Basis → ℝ × ℝ × ℝ
  | .inl i => ![t 0, t 0, t 1, t 1, t 1] i
  | .inr _ => (1 / 4 * (t 2).1, 1 / 4 * (t 2).2.1, 1 / 4 * (t 2).2.2)
theorem CB_le (b : Basis) {s : Piece} {r v : ℂ} {t : Fin 3 → ℝ × ℝ × ℝ} (h : ∀ k i, LeT (t k) (E k i s r v)) : LeT (bB t b) (CB b s r v) := by
  rcases b with i | i
  · fin_cases i
    · exact (((h 0 1).sub (h 0 2)).sc (c := 1 / 2) (by norm_num)).mono (le_of_eq (by change _ = (t 0).1; ring)) (le_of_eq (by change _ = (t 0).2.1; ring)) (le_of_eq (by change _ = (t 0).2.2; ring))
    · exact (((((h 0 0).sc (c := 2) (by norm_num)).sub (h 0 1)).sub (h 0 2)).sc (c := 1 / 4) (by norm_num)).mono (le_of_eq (by change _ = (t 0).1; ring)) (le_of_eq (by change _ = (t 0).2.1; ring)) (le_of_eq (by change _ = (t 0).2.2; ring))
    · exact h 1 0
    · exact h 1 1
    · exact h 1 2
  · exact (h 2 i).sc (c := 1 / 4) (by norm_num)

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Basis
