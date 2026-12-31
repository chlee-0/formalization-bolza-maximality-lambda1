/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Replay
import Bolza.KYFiniteReplay.ThreePathAdmissible
import Bolza.KYFiniteReplay.ThreePathIntervals

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ThreePathReplay

open Basic (Cell Problem)
open Analytic (Tables)
open Replay (Action)
open ThreePathIntervals (Endpoints halfLength upperTwist)
open PaperSkeleton.ThetaCoordinates (coordinates)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)

/-- The certified strict endpoint test excludes the entire current cell. -/
theorem checked_exclusion {problem : Problem} {data : Tables} {Q : Cell}
    (physical : ∀ p, problem.admissible p → Admissible p)
    (D : Endpoints data.scalars Q) (ha : ∀ i, 0 < halfLength Q i) (hTest : D.Test) :
    Action.checked problem data Q (.excludeGeometry .threePath) := by
  intro scalars p hp hx
  have hLength (i : Fin 3) : (halfLength Q i : ℝ) ≤ p.lengths.val i / 2 := by
    have hl : (Q.lengths.lo i : ℝ) ≤ p.lengths.val i := (hx (.inl i)).1
    simpa only [halfLength, Rat.cast_div, Rat.cast_ofNat] using
      div_le_div_of_nonneg_right hl (show (0 : ℝ) ≤ 2 by norm_num)
  have hTwist (i : Fin 3) : |p.ratios i| ≤ (upperTwist Q i : ℝ) := by
    have hw : (Q.twists i).contains (p.ratios i) := hx (.inr i)
    rw [upperTwist, Rat.cast_max, Rat.cast_neg, abs_le]
    constructor
    · exact (neg_le_neg (le_max_left (-((Q.twists i).lo : ℝ)) ((Q.twists i).hi : ℝ))).trans
        (by simpa only [neg_neg] using hw.1)
    · exact hw.2.trans (le_max_right _ _)
  have hh (i : Fin 3) : 0 ≤ upperTwist Q i :=
    Rat.cast_nonneg.mp ((abs_nonneg (p.ratios i)).trans (hTwist i))
  have hUpper (i : Fin 3) :
      Real.cosh (p.lengths.val i / 2) ≤ ((D.upperCosh i).hi : ℝ) := by
    have hlen : p.lengths.val i / 2 ≤ (Q.lengths.hi i : ℝ) / 2 :=
      div_le_div_of_nonneg_right (hx (.inl i)).2 (by norm_num)
    have hnonneg := (half_pos (p.lengths.property i)).le
    have hcos : Real.cosh (p.lengths.val i / 2) ≤ Real.cosh ((Q.lengths.hi i : ℝ) / 2) :=
      Real.cosh_le_cosh.mpr (by
        simpa only [abs_of_nonneg hnonneg, abs_of_nonneg (hnonneg.trans hlen)] using hlen)
    exact hcos.trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (scalars.2.2.1 _ _ (D.upperCosh_at i)).2)
  exact ThreePathAdmissible.excludes p (physical p hp)
    (fun i => Rat.cast_pos.mpr (ha i)) hLength hUpper hTwist
    (D.sound scalars ha hh hTest)

end Bolza.KYFiniteReplay.ThreePathReplay

#print axioms Bolza.KYFiniteReplay.ThreePathReplay.checked_exclusion
