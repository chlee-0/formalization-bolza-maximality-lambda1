/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.AnyCut
import Bolza.PaperSkeleton.KYGlobal.FoldWord
import Bolza.HaasSusskindSeparatorFromPair
import Bolza.PeakTriple.SpokePairPeriods
import Bolza.PaperSkeleton.BolzaFN.Fiber.GeodesicTrace

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.SeparatingWord

open Set Model Geodesics ClosedGeodesics ClosedGeodesicsHomotopy
open BersDraft.Hyperelliptic (Hyperelliptic)
open BersDraft.HyperellipticQuotientBranchChart (BranchChart)
open BersDraft.PeakMarkedClasses (length_eq_translation_of_represents)
open HyperellipticQuotientG9SeparatorCrossingPair (CrossingPair)
open HyperellipticQuotientG9SeparatorDeckCommutator
open HyperellipticQuotientG9SeparatorNarrowNeighborhood (narrowCommutatorNeighborhood)
open HyperellipticQuotientG9SeparatorStraightening (straighten_boundary)
open G4AmbientCoverRestrictedStraightening (ambient_boundary_straightening)
open G4EssentialTorusCutGeodesic (separating_of_ambient_rim)
open PeakMarkedChart.G5Periods (Periods word word_lift)
open PeakTriple.SpokeNativePeriod (MarkedPeriod)
open PeakTriple.SpokePairPeriods (periods_of_marked_spokes)
open ThinPartUniformizingAction (nativeSL2)
open ThinPartSurfaceLift (comm)
open scoped UpperHalfPlane MatrixGroups

/-- The actual commutator of the two based periods represents one traversal
of a separating simple closed geodesic. -/
theorem exists_separating_of_periods {X : GenusTwo} {P : CrossingPair X} (E : Periods P) :
    ∃ γ : SimpleGeodesic X.val,
      (¬ IsPreconnected (range γ.path)ᶜ) ∧ Represents X.val (comm E.a E.b) γ.path := by
  obtain ⟨N, _, hw⟩ := narrowCommutatorNeighborhood X P E.first E.second univ
    E.first_trace E.second_trace E.first_inj E.second_inj isOpen_univ (subset_univ P.trace)
  have hess := essential_of_commutator_class E.first E.second N.boundary
    E.first_lift E.second_lift E.crossing hw
  obtain ⟨γ, hγ⟩ := straighten_boundary N.boundary hess N.embedded
  obtain ⟨H, hH⟩ := ambient_boundary_straightening X N.base N.boundary γ N.embedded hγ
  exact ⟨γ, separating_of_ambient_rim N γ H hH,
    represents_of_freeHomotopic X.val _ (word E) γ.path (word_lift E).represents (hw.trans hγ)⟩

/-- The same two marked periods give the trace and the length of the
separator on the original genus-two surface. -/
theorem exists_long_separating_word {X : GenusTwo} {h : Hyperelliptic X} (P : CrossingPair X)
    {o a b : ℍ} {O : BranchChart h o} {A : BranchChart h a} {B : BranchChart h b}
    (J : MarkedPeriod P.first O B) (K : MarkedPeriod P.second O A)
    (hlevel : ShortestMatching.level ≤ lambda1 X.val) :
    ∃ γ : SimpleGeodesic X.val, (¬ IsPreconnected (range γ.path)ᶜ) ∧
      Constants.cutLength < γ.length ∧
      |((FoldWord.wordSL o a b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| =
        2 * Real.cosh (γ.length / 2) := by
  let E := periods_of_marked_spokes P J K
  obtain ⟨γ, hsep, hrep⟩ := exists_separating_of_periods E
  have hword : nativeSL2 (FoldWord.wordSL o a b) =
      ((comm E.a E.b : X.val.group) : ℍ ≃ᵢ ℍ) := by
    rw [FoldWord.word_native O A B]
    change _ = (J.motion : ℍ ≃ᵢ ℍ) * (K.motion : ℍ ≃ᵢ ℍ) *
      (J.motion : ℍ ≃ᵢ ℍ)⁻¹ * (K.motion : ℍ ≃ᵢ ℍ)⁻¹
    rw [J.turns, K.turns]
  have hne : comm E.a E.b ≠ 1 := deck_commutator_ne_one E.crossing
  have htr := BolzaFN.Fiber.deck_trace X.val (comm E.a E.b) hne _ hword
  rw [← length_eq_translation_of_represents γ hrep] at htr
  refine ⟨γ, hsep, AnyCut.separating_simpleGeodesic_length_gt X γ hsep hlevel, ?_⟩
  rw [Matrix.trace_fin_two]
  linarith only [htr]

/-- The separating test at the supplied developed fold offsets.
The cosh identities refer to the same lifts as the two marked periods. -/
theorem separating_test_of_marked_folds {X : GenusTwo} {h : Hyperelliptic X} (P : CrossingPair X)
    {o a b : ℍ} {O : BranchChart h o} {A : BranchChart h a} {B : BranchChart h b}
    (J : MarkedPeriod P.first O B) (K : MarkedPeriod P.second O A)
    (hlevel : ShortestMatching.level ≤ lambda1 X.val)
    {ai aj ak q r r' : ℝ} (hi : 0 < ai) (hj : 0 < aj)
    (hr : Real.cosh (r - r') = Real.cosh aj)
    (hbo : Real.cosh (dist b o) = Real.cosh aj)
    (hoa : Real.cosh (dist o a) =
      (Real.cosh ak + Real.cosh ai * Real.cosh aj) / (Real.sinh ai * Real.sinh aj) *
        Real.cosh q * Real.cosh r + Real.sinh q * Real.sinh r)
    (hba : Real.cosh (dist b a) =
      (Real.cosh ak + Real.cosh ai * Real.cosh aj) / (Real.sinh ai * Real.sinh aj) *
        Real.cosh q * Real.cosh r' + Real.sinh q * Real.sinh r') :
    Real.cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * Real.sinh ai ^ 2 <
      FoldWord.disc (Real.cosh ai) (Real.cosh aj) (Real.cosh ak) * Real.cosh q ^ 2 := by
  obtain ⟨γ, _, hlen, htrace⟩ := exists_long_separating_word P J K hlevel
  have hshort : (7537 / 1000 : ℝ) < Constants.cutLength := by
    norm_num [Constants.cutLength]
  exact FoldWord.sepTest_of_word (Real.sinh_pos_iff.mpr hi).ne'
    (Real.sinh_pos_iff.mpr hj).ne' (Real.sinh_sq ai) (Real.sinh_sq aj)
    hr hbo hoa hba htrace (hshort.trans hlen)

end Bolza.PaperSkeleton.KYGlobal.SeparatingWord

#print axioms Bolza.PaperSkeleton.KYGlobal.SeparatingWord.exists_separating_of_periods
#print axioms Bolza.PaperSkeleton.KYGlobal.SeparatingWord.exists_long_separating_word

#print axioms Bolza.PaperSkeleton.KYGlobal.SeparatingWord.separating_test_of_marked_folds
