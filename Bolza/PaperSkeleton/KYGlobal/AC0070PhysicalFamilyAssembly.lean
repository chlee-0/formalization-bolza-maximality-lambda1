/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamily

/-! The global-chart step of the KY proof specialized to the physical
theta surface. Its compact and chart inputs concern the very member on
which the finite comparison uses Rayleigh. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamilyAssembly

open Model Reference HarmonicModel
open Theta (Point)
open ShortestMatching (Admissible TestFunctions distortionTest level GlobalChart)
open AC0070PhysicalFamily (atPoint CompactReduction FiniteComparison ChartReduction)

/-- A high first eigenvalue rules out the trial decision for this physical member. -/
theorem distortion_neg_of_spectral {tests : TestFunctions} (finite : FiniteComparison tests)
    (p : Point) (hp : Admissible p) (hlevel : level ≤ lambda1 (atPoint p).val) :
    distortionTest tests p < 0 := by
  obtain ⟨cells, cover, decision⟩ := finite.boxes
  obtain ⟨Q, hQ, hpQ⟩ := cover p hp
  rcases decision Q hQ with inside | trial
  · exact (inside p hp hpQ).trans (by norm_num)
  · obtain ⟨z, _, hz⟩ := trial
    exact False.elim ((not_lt_of_ge (finite.rayleigh p hp hlevel z))
      ((hz p hp hpQ).trans_le (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))))

/-- The original global-chart conclusion from reductions on the physical family. -/
theorem globalChart_of_parts {B : BolzaWitness} {chart : HarmonicChart B} {tests : TestFunctions}
    (compact : CompactReduction) (finite : FiniteComparison tests)
    (chartReduction : ChartReduction B chart tests) : GlobalChart B chart := by
  intro Y hY
  obtain ⟨p, hp, hi⟩ := compact Y hY
  have hlevel : level ≤ lambda1 (atPoint p).val := by
    rw [← _root_.Bolza.PaperSkeleton.IsometricSpectrum.isometricSpectrum _ _ hi]
    exact hY
  obtain ⟨F, hF, hn⟩ := chartReduction p hp (distortion_neg_of_spectral finite p hp hlevel)
  exact ⟨F, hi.trans hF, hn⟩

end Bolza.PaperSkeleton.KYGlobal.AC0070PhysicalFamilyAssembly
