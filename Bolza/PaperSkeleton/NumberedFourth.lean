/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/

import Bolza.PaperSkeleton.NumberedSpectrum
import Bolza.Ac0060SpectralFourthHeatProof

noncomputable section

namespace Bolza.PaperSkeleton.Model

/-- The fourth positive slot counts repetitions and excludes the constant mode. -/
theorem eigenvalue_four (X : Surface) :
    letI := regularMetric X
    eigenvalue X 4 = ThinPartFormMinMax.formFourthValue X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback
      (ThinPartAmbientL2.canonicalCover X.group X.disjoint) := by
  letI := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group)
  letI := regularMetric X
  obtain ⟨a, hm, ht, hz, hp, hc, h4⟩ :=
    Ac0060SpectralFourthHeatProof.exists_counted_fourth X.group X.disjoint
      X.projection X.quotient X.projection_eq X.localDiffeo X.pullback
      (ThinPartAmbientL2.canonicalCover X.group X.disjoint)
  have ha : NumbersSpectrum X a := ⟨hm, ht, hz, hp, hc⟩
  exact (congrFun (eigenvalue_eq_of_numbering ha) 4).trans h4.symm

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.eigenvalue_four
