/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.DevelopedChord
import Bolza.PaperSkeleton.KYGlobal.SeparatingWord
import Bolza.HyperellipticQuotientG9SeparatorClosingPeriods

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.ChordSeparatingWord

open Set Model Geodesics
open BersDraft.Hyperelliptic
open BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open BersDraft.HyperellipticQuotientBranchChart (BranchChart)
open HyperellipticQuotientG9SeparatorClosingPeriods (closing_periods_of_developed_spokes)
open PeakTriple.SpokeDevelop (Edge)
open KYGlobal
open scoped UpperHalfPlane MatrixGroups

/-- A developed slit and chord meeting only at their common branch value
supply the marked periods used in the separating-word trace estimate. -/
theorem exists_long_word_of_developed_chord {X : GenusTwo} {h : Hyperelliptic X}
    {p : X.val.carrier} (hp : p ∈ fixedPoints h) {v w : Space h}
    {α : BranchArc h (project h p) v} {β : BranchArc h (project h p) w}
    {o a b : ℍ} (F : Edge α o b) (G : Edge β o a)
    (hcross : range α.path ∩ range β.path = {project h p})
    (O : BranchChart h o) (A : BranchChart h a) (B : BranchChart h b)
    (hlevel : ShortestMatching.level ≤ lambda1 X.val) :
    ∃ γ : SimpleGeodesic X.val, (¬ IsPreconnected (range γ.path)ᶜ) ∧
      Constants.cutLength < γ.length ∧
      |((FoldWord.wordSL o a b : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| =
        2 * Real.cosh (γ.length / 2) := by
  obtain ⟨P, _, hα, hβ⟩ := DevelopedChord.exists_crossing_pair h hp α β hcross
  obtain ⟨⟨J, K⟩⟩ := closing_periods_of_developed_spokes P F G hα.symm hβ.symm O A B
  exact SeparatingWord.exists_long_separating_word P J K hlevel

end Bolza.PaperSkeleton.ShortestMatching.ChordSeparatingWord

#print axioms Bolza.PaperSkeleton.ShortestMatching.ChordSeparatingWord.exists_long_word_of_developed_chord
