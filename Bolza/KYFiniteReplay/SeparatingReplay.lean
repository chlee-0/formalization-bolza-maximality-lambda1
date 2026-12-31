/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Replay
import Bolza.KYFiniteReplay.SeparatingAdmissible
import Bolza.KYFiniteReplay.SeparatingIntervals

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.SeparatingReplay

open Basic (Cell Interval Problem)
open Analytic (Tables ScalarEnclosure)
open Replay (Action GeometryTest TrimChecked)
open TwistGeometry (Trim)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.ThetaCoordinates (coordinates)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)

/-- The separating test at an absolute twist endpoint in a particular cell.
Every interval is read from the same scalar table used by the replay. -/
def CheckedAt (data : Tables) (Q : Cell) (i : Fin 3) (e : ℚ) : Prop :=
  0 < Q.lengths.lo i ∧
    ∃ X Y M C Z T : Interval,
      data.scalars.cosh (Q.lengths.hi (i + 1) / 2) = some X ∧
      data.scalars.cosh (Q.lengths.hi (i + 2) / 2) = some Y ∧
      data.scalars.cosh (Q.lengths.hi i / 2) = some M ∧
      data.scalars.cosh (Q.lengths.lo i / 2) = some C ∧
      data.scalars.cosh ((Q.lengths.lo i / 2) * e) = some Z ∧
      data.scalars.cosh (7537 / 1000 / 4) = some T ∧
      SeparatingIntervals.Test X.hi Y.hi M.hi C Z T

/-- A separating check forces the absolute twist strictly above the
tested endpoint for each admissible point in the cell. -/
theorem abs_twist_gt {problem : Problem} {data : Tables} {Q : Cell}
    {i : Fin 3} {e : ℚ} (hTest : CheckedAt data Q i e)
    (scalars : ScalarEnclosure problem data.scalars)
    (p : Point) (hp : Admissible p) (hbox : Q.box.contains (coordinates p)) :
    (e : ℝ) < |p.ratios i| := by
  obtain ⟨hlo, X, Y, M, C, Z, T, hX, hY, hM, hC, hZ, hT, h⟩ := hTest
  let A : ℝ := (Q.lengths.lo i : ℝ) / 2
  have ha : 0 < A := half_pos (by exact_mod_cast hlo)
  have hlen : A ≤ p.lengths.val i / 2 := by
    have hlower : (Q.lengths.lo i : ℝ) ≤ p.lengths.val i := (hbox (.inl i)).1
    exact div_le_div_of_nonneg_right hlower (by norm_num)
  have coshes := scalars.2.2.1
  have hUpper (j : Fin 3) (I : Interval)
      (hI : data.scalars.cosh (Q.lengths.hi j / 2) = some I) :
      Real.cosh (p.lengths.val j / 2) ≤ (I.hi : ℝ) := by
    have hUpperLen : p.lengths.val j ≤ (Q.lengths.hi j : ℝ) := (hbox (.inl j)).2
    have hCompared : p.lengths.val j / 2 ≤ (Q.lengths.hi j : ℝ) / 2 :=
      div_le_div_of_nonneg_right hUpperLen (by norm_num)
    have hNonneg := (half_pos (p.lengths.property j)).le
    have hCosh : Real.cosh (p.lengths.val j / 2) ≤
        Real.cosh ((Q.lengths.hi j : ℝ) / 2) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hNonneg, abs_of_nonneg (hNonneg.trans hCompared)]
      exact hCompared)
    exact hCosh.trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (coshes (Q.lengths.hi j / 2) I hI).2)
  have hC' : C.contains (Real.cosh A) := by
    simpa only [A, Rat.cast_div, Rat.cast_ofNat] using coshes (Q.lengths.lo i / 2) C hC
  have hZ' : Z.contains (Real.cosh (A * (e : ℝ))) := by
    simpa only [A, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] using
      coshes ((Q.lengths.lo i / 2) * e) Z hZ
  have hT' : T.contains (Real.cosh ((7537 / 1000 : ℝ) / 4)) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using coshes (7537 / 1000 / 4) T hT
  exact SeparatingAdmissible.abs_twist_gt p hp i ha hlen
    (hUpper (i + 1) X hX) (hUpper (i + 2) Y hY) (hUpper i M hM)
    (SeparatingIntervals.sound h hC' hZ' hT')

theorem checked_exclusion {problem : Problem} {data : Tables} {Q : Cell} {i : Fin 3}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (hTest : CheckedAt data Q i (max (-(Q.twists i).lo) (Q.twists i).hi)) :
    Action.checked problem data Q (.excludeGeometry (.separating i)) := by
  intro scalars p hp hx
  have hlower : ((Q.twists i).lo : ℝ) ≤ p.ratios i := (hx (.inr i)).1
  have hupper : p.ratios i ≤ ((Q.twists i).hi : ℝ) := (hx (.inr i)).2
  have hBound : |p.ratios i| ≤ ((max (-(Q.twists i).lo) (Q.twists i).hi : ℚ) : ℝ) := by
    rw [Rat.cast_max, Rat.cast_neg, abs_le]
    exact ⟨by linarith only [hlower, le_max_left (-((Q.twists i).lo : ℝ)) ((Q.twists i).hi : ℝ)],
      hupper.trans (le_max_right _ _)⟩
  exact (not_lt_of_ge hBound) (abs_twist_gt hTest scalars p (physical p hp) hx)

theorem checked_lower {problem : Problem} {data : Tables} {Q : Cell} {i : Fin 3} {q : ℚ}
    (physical : ∀ p, problem.admissible p → Admissible p) (hsign : 0 ≤ (Q.twists i).lo)
    (hlo : (Q.twists i).lo ≤ q) (hhi : q ≤ (Q.twists i).hi)
    (hTest : CheckedAt data Q i q) :
    TrimChecked problem data Q (.lower i q) := by
  refine ⟨hlo, hhi, fun scalars p hp hx hremoved => ?_⟩
  have hlower : ((Q.twists i).lo : ℝ) ≤ p.ratios i := (hx (.inr i)).1
  have hs : 0 ≤ p.ratios i := (by exact_mod_cast hsign : 0 ≤ ((Q.twists i).lo : ℝ)).trans hlower
  have hkeep := abs_twist_gt hTest scalars p (physical p hp) hx
  rw [abs_of_nonneg hs] at hkeep
  exact (not_lt_of_ge hkeep.le) (show p.ratios i < (q : ℝ) from hremoved)

theorem checked_upper {problem : Problem} {data : Tables} {Q : Cell} {i : Fin 3} {q : ℚ}
    (physical : ∀ p, problem.admissible p → Admissible p) (hsign : (Q.twists i).hi ≤ 0)
    (hlo : (Q.twists i).lo ≤ q) (hhi : q ≤ (Q.twists i).hi)
    (hTest : CheckedAt data Q i (-q)) :
    TrimChecked problem data Q (.upper i q) := by
  refine ⟨hlo, hhi, fun scalars p hp hx hremoved => ?_⟩
  have hupper : p.ratios i ≤ ((Q.twists i).hi : ℝ) := (hx (.inr i)).2
  have hs : p.ratios i ≤ 0 := hupper.trans (by exact_mod_cast hsign)
  have hkeep := abs_twist_gt hTest scalars p (physical p hp) hx
  rw [Rat.cast_neg, abs_of_nonpos hs] at hkeep
  exact (not_lt_of_ge (le_of_lt (neg_lt_neg_iff.mp hkeep)))
    (show (q : ℝ) < p.ratios i from hremoved)

end Bolza.KYFiniteReplay.SeparatingReplay

#print axioms Bolza.KYFiniteReplay.SeparatingReplay.abs_twist_gt
#print axioms Bolza.KYFiniteReplay.SeparatingReplay.checked_exclusion
#print axioms Bolza.KYFiniteReplay.SeparatingReplay.checked_lower
#print axioms Bolza.KYFiniteReplay.SeparatingReplay.checked_upper
