/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadout
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutRegion
import Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordBothBanks
import Bolza.PaperSkeleton.ShortestMatching.DevelopedSeam
import Bolza.PaperSkeleton.KYGlobal.SeparatingFoldFormula
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Join the two alternative matching comparisons and the separating test
on the same centered and marked shortest double. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.CompactFromMarkedFolds

open Model Theta
open HyperbolicPants.Gluing (cuffIndex)
open ThetaFamily.CuffCircle (period)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open MatchedPants (slitLengths)
open KYGlobal.ShortestMatching (CompactReduction)
open private sepTest from Bolza.PaperSkeleton.KYGlobal.ShortestMatching

/-- The native shortest matching realizes an admissible point in a family
whose surfaces are the physical closed doubles. -/
theorem exists_admissible_closed_double (X : GenusTwo)
    (hlevel : KYGlobal.ShortestMatching.level ≤ lambda1 X.val) :
    ∃ p : Point, KYGlobal.ShortestMatching.Admissible p ∧
      Isometric X.val (closedDoubleFamily p.lengths (twist p)).val := by
  obtain ⟨_, _, slits, p, _, _, _, hl, horder, hwindow, hsign, hratios, hfold, ⟨M⟩⟩ :=
    AC0070FoldReadout.exists_marked_fold_window X hlevel
  rcases p with ⟨l, u⟩
  change l = slitLengths slits at hl
  subst l
  let p : Point := ⟨slitLengths slits, u⟩
  let r (j : Fin 3) := p.lengths.val j / 2 * p.ratios j
  have ha (j : Fin 3) : (thetaHexagon (slitLengths slits)).length (cuffIndex j) =
      p.lengths.val j / 2 :=
    HyperbolicPants.Lengths.hexagon_length (slitLengths slits).val (slitLengths slits).property j
  have ht (j : Fin 3) :
      ((2 * r j : ℝ) : AddCircle (period (thetaHexagon (slitLengths slits)) j)) =
        (twist p j : AddCircle (period (thetaHexagon (slitLengths slits)) j)) := by
    rw [show 2 * r j = twist p j by unfold r twist; ring]
  have hcap (j : Fin 3) : |r j| ≤ (thetaHexagon (slitLengths slits)).length (cuffIndex j) / 2 := by
    have hj : 0 ≤ p.lengths.val j / 2 := div_nonneg (p.lengths.property j).le (by norm_num)
    calc
      |r j| = (p.lengths.val j / 2) * |p.ratios j| := by
        change |(p.lengths.val j / 2) * p.ratios j| = _
        rw [abs_mul, abs_of_nonneg hj]
      _ ≤ (p.lengths.val j / 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_le.mpr (hratios j)) hj
      _ = (thetaHexagon (slitLengths slits)).length (cuffIndex j) / 2 := by rw [ha]; ring
  have hsep (i : Fin 3) : sepTest p i := by
    apply KYGlobal.SeparatingFoldFormula.sepTest_of_cyclic_fold_bound p i
    have htest := AC0070PhysicalChordBothBanks.separating_test_both_banks_of_upstream
      DevelopedSeam.affineScore_lt_zero_on_open_spoke
      DevelopedSeam.exists_spoke_crossing_seam_side DevelopedSeam.exists_arclength_line
      slits M.iso M.quotient M.conjugates M.square M.trace hlevel i (r i) (r (i + 1))
      (ht i) (ht (i + 1)) (hcap i) (hcap (i + 1))
    change Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 *
        Real.sinh ((thetaHexagon (slitLengths slits)).length (cuffIndex i)) ^ 2 <
      KYGlobal.FoldWord.disc
        (Real.cosh ((thetaHexagon (slitLengths slits)).length (cuffIndex i)))
        (Real.cosh ((thetaHexagon (slitLengths slits)).length (cuffIndex (i + 1))))
        (Real.cosh ((thetaHexagon (slitLengths slits)).length (cuffIndex (i + 2)))) *
        Real.cosh (r i) ^ 2 at htest
    simpa only [ha, r] using htest
  have hbound (i : Fin 3) : 2.73 < p.lengths.val i ∧ p.lengths.val i < 5.46 := by
    have hlow : (273 : ℝ) / 100 < p.lengths.val i := (hwindow i).1
    have hhigh : p.lengths.val i < (1317 : ℝ) / 250 := (hwindow i).2
    refine ⟨?_, hhigh.trans (by norm_num)⟩
    rw [show (2.73 : ℝ) = 273 / 100 by norm_num]
    exact hlow
  refine ⟨p, (AC0070FoldReadoutRegion.admissible_iff p).mpr
    ⟨horder, hbound, hsign, hratios, ?_, hfold⟩, ?_⟩
  · intro i
    exact hsep i
  · exact ⟨M.iso⟩

theorem compactReduction {T : ThetaFamily} (hT : T.surface = closedDoubleFamily) :
    CompactReduction T := by
  intro X hlevel
  obtain ⟨p, hp, hi⟩ := exists_admissible_closed_double X hlevel
  exact ⟨p, hp, by simpa only [Theta.atPoint, hT] using hi⟩

#print axioms exists_admissible_closed_double

end Bolza.PaperSkeleton.ShortestMatching.CompactFromMarkedFolds

#print axioms Bolza.PaperSkeleton.ShortestMatching.CompactFromMarkedFolds.compactReduction
