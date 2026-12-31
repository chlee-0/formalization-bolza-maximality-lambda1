/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.LengthIntervals
import Bolza.KYFiniteReplay.PhaseGrid

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialEntryIntervals

open Analytic (Basis Block Coefficients lowerEntry)
open Basic (Interval)
open LengthIntervals (polarInterval polarInterval_contains)
open LengthPolarization (polarEval)

private abbrev Bounds := S33PsiIntervalArithmetic.Interval

private def bounds (I : Interval) : Bounds := ⟨I.lo, I.hi⟩

/-- One centering interval per block, computed using the upper endpoint
of the density error. Its outward grid is the one used for the phases. -/
def centering (pi : Interval) (U : ℚ) : Interval :=
  PhaseGrid.round ⟨(383818 / 100000) / (2 * pi.hi - 2 * U),
    (383818 / 100000) / (2 * pi.lo - 2 * U)⟩

theorem centering_contains {pi : Interval} {U : ℚ} (hPi : pi.contains Real.pi)
    (hArea : U < pi.lo) :
    (centering pi U).contains ((383818 / 100000 : ℝ) / (2 * Real.pi - 2 * (U : ℝ))) := by
  have hU : (U : ℝ) < (pi.lo : ℝ) := Rat.cast_lt.mpr hArea
  have hLo : 0 < 2 * (pi.lo : ℝ) - 2 * (U : ℝ) := by linarith only [hU]
  have hLoPi : 2 * (pi.lo : ℝ) - 2 * (U : ℝ) ≤ 2 * Real.pi - 2 * (U : ℝ) :=
    by linarith only [hPi.1]
  have hPiHi : 2 * Real.pi - 2 * (U : ℝ) ≤ 2 * (pi.hi : ℝ) - 2 * (U : ℝ) :=
    by linarith only [hPi.2]
  unfold centering
  apply PhaseGrid.round_contains
  simp only [Interval.contains, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (hLo.trans_le hLoPi) hPiHi,
    div_le_div_of_nonneg_left (by norm_num) hLo hLoPi⟩

/-- Center the even block with the polarized mean product. In the odd
block the mean vanishes, so the uncentered row supplies the entry. -/
def matrix (B : Block) (β : Interval) (v w : Fin 3 → ℚ) : Basis → Basis → Bounds
  | .inl i, .inl j =>
    let P := bounds (polarInterval (B.P (.inl (lowerEntry i j))) v w)
    let Hi := bounds (polarInterval (B.H i) v w)
    let Hj := bounds (polarInterval (B.H j) v w)
    P.add ((bounds β).mul (Hi.mul Hj))
  | .inr i, .inr j => bounds (polarInterval (B.P (.inr (lowerEntry i j))) v w)
  | .inl _, .inr _ | .inr _, .inl _ => ⟨0, 0⟩

theorem contains_even {B : Block} {a : Coefficients} {β : Interval} {βR : ℝ}
    (ha : a.enclosed B) (hβ : β.contains βR) (v w : Fin 3 → ℚ) (i j : Fin 5) :
    (matrix B β v w (.inl i) (.inl j)).Contains
      (polarEval (a.P (.inl (lowerEntry i j))) (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) +
        βR * (polarEval (a.H i) (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) *
          polarEval (a.H j) (fun k => (v k : ℝ)) (fun k => (w k : ℝ)))) := by
  have hp : (bounds (polarInterval (B.P (.inl (lowerEntry i j))) v w)).Contains _ :=
    polarInterval_contains (ha.1 (.inl (lowerEntry i j))) v w
  have hi : (bounds (polarInterval (B.H i) v w)).Contains _ :=
    polarInterval_contains (ha.2.1 i) v w
  have hj : (bounds (polarInterval (B.H j) v w)).Contains _ :=
    polarInterval_contains (ha.2.1 j) v w
  have hb : (bounds β).Contains βR := hβ
  exact S33PsiIntervalArithmetic.Interval.contains_add hp
    (S33PsiIntervalArithmetic.Interval.contains_mul hb
      (S33PsiIntervalArithmetic.Interval.contains_mul hi hj))

theorem contains_odd {B : Block} {a : Coefficients} (β : Interval)
    (ha : a.enclosed B) (v w : Fin 3 → ℚ) (i j : Fin 3) :
    (matrix B β v w (.inr i) (.inr j)).Contains
      (polarEval (a.P (.inr (lowerEntry i j))) (fun k => (v k : ℝ)) (fun k => (w k : ℝ))) :=
  polarInterval_contains (ha.1 (.inr (lowerEntry i j))) v w

end Bolza.KYFiniteReplay.TrialEntryIntervals

#print axioms Bolza.KYFiniteReplay.TrialEntryIntervals.centering_contains
#print axioms Bolza.KYFiniteReplay.TrialEntryIntervals.contains_even
#print axioms Bolza.KYFiniteReplay.TrialEntryIntervals.contains_odd
