/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.HarmonicModel
import Bolza.PaperSkeleton.IsometricSpectrum
import Bolza.PaperSkeleton.KYGlobal.ShortestMatchingComparison

/-! Section 6 of the KY manuscript on the actual harmonic chart.
The proof assembles the named analytic and geometric inputs. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.ShortestMatching

open Model Reference HarmonicModel Theta ThetaCoordinates RationalBoxes
open scoped BigOperators

/-- The chart obligation combines theta-wp and integrated-chart at the
same point and for the same length-map energy as the finite comparison. -/
def ChartReduction (B : BolzaWitness) (chart : HarmonicChart B)
    (T : ThetaFamily) (tests : TestFunctions) : Prop :=
  ∀ p, Admissible p → distortionTest tests p < 0 →
    ∃ F, Isometric (atPoint T p).val (chart.member F).val ∧ wpNorm B F < 3 / 10

def GlobalChart (B : BolzaWitness) (chart : HarmonicChart B) : Prop :=
  ∀ Y : GenusTwo, level ≤ lambda1 Y.val →
    ∃ F, Isometric Y.val (chart.member F).val ∧ wpNorm B F < 3 / 10

theorem globalChart_of_parts {B : BolzaWitness} {chart : HarmonicChart B}
    {T : ThetaFamily} {tests : TestFunctions} (compact : CompactReduction T)
    (finite : FiniteComparison T tests) (chartReduction : ChartReduction B chart T tests) :
    GlobalChart B chart := by
  intro Y hY
  obtain ⟨p, hp, hi⟩ := compact Y hY
  have hl : level ≤ lambda1 (atPoint T p).val := by
    rw [← _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ hi]
    exact hY
  obtain ⟨cells, cover, decision⟩ := finite.boxes
  obtain ⟨Q, hQ, hpQ⟩ := cover p hp
  have hG : distortionTest tests p < 0 := by
    rcases decision Q hQ with inside | trial
    · exact (inside p hp hpQ).trans (by norm_num)
    · obtain ⟨z, _, hz⟩ := trial
      exact False.elim ((not_lt_of_ge (finite.rayleigh p hp hl z))
        ((hz p hp hpQ).trans_le (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))))
  obtain ⟨F, hf, hn⟩ := chartReduction p hp hG
  exact ⟨F, hi.trans hf, hn⟩

def Ball30 (B : BolzaWitness) (chart : HarmonicChart B) : Prop :=
  ∀ F, 0 < wpNorm B F → wpNorm B F ≤ 3 / 10 →
    lambda1 (chart.member F).val < lambda1 (surface B)

end Bolza.PaperSkeleton.KYGlobal.ShortestMatching

#print axioms Bolza.PaperSkeleton.KYGlobal.ShortestMatching.globalChart_of_parts
