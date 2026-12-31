/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.ChordSeparatingWord

/-! The literal S42 separator comparison on the native separating word.
The three cosh inputs refer to the same lifted points as the word. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordWord

open Set Model
open BersDraft.Hyperelliptic BersDraft.HyperellipticQuotientBasic
open BersDraft.HyperellipticQuotientBranchArc (BranchArc)
open BersDraft.HyperellipticQuotientBranchChart (BranchChart)
open PeakTriple.SpokeDevelop (Edge)
open KYGlobal
open scoped UpperHalfPlane MatrixGroups

/-- The slit and chord give the strict S42 separator comparison at
`7537 / 1000` under `ShortestMatching.level = 383818 / 100000`. -/
theorem separating_test_7537_of_developed_chord {X : GenusTwo} {h : Hyperelliptic X}
    {p : X.val.carrier} (hp : p ∈ fixedPoints h) {v w : Space h}
    {α : BranchArc h (project h p) v} {β : BranchArc h (project h p) w}
    {o a b : ℍ} (F : Edge α o b) (G : Edge β o a)
    (hcross : range α.path ∩ range β.path = {project h p})
    (O : BranchChart h o) (A : BranchChart h a) (B : BranchChart h b)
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
  obtain ⟨γ, _, hlen, htrace⟩ :=
    ChordSeparatingWord.exists_long_word_of_developed_chord hp F G hcross O A B hlevel
  have hcut : (7537 / 1000 : ℝ) < γ.length :=
    (show (7537 / 1000 : ℝ) < Constants.cutLength by norm_num [Constants.cutLength]).trans hlen
  exact FoldWord.sepTest_of_word (o := o) (a := a) (b := b) (Real.sinh_pos_iff.mpr hi).ne'
    (Real.sinh_pos_iff.mpr hj).ne' (Real.sinh_sq ai) (Real.sinh_sq aj)
    hr hbo hoa hba htrace hcut

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordWord
