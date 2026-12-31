/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching
import Bolza.ThinBalancedCut.Assembly
import Bolza.CoarseCompactReduction.Wave5.SeparatingCut
import Mathlib.Tactic.ByContra

/-! The separating length bound from the verified native balanced-cut theorem. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.AnyCut

open Model Geodesics Constants
open ShortestMatching (level)

theorem cutLength_lt_total (X : GenusTwo) (c : BalancedCut X.val)
    (hlevel : level ≤ lambda1 X.val) : cutLength < c.total := by
  by_contra! hshort
  have hcut := ThinBalancedCut.Assembly.thinParts X c hshort
  have hgap : cutBound < level := by norm_num [cutBound, level]
  exact (not_le_of_gt hgap) (hlevel.trans hcut)

theorem separating_length_gt (X : GenusTwo) (c : BalancedCut X.val)
    (γ : SimpleGeodesic X.val) (hlength : c.total = γ.length)
    (hlevel : level ≤ lambda1 X.val) : (7537 / 1000 : ℝ) < γ.length := by
  rw [← hlength]
  exact (show (7537 / 1000 : ℝ) < cutLength by norm_num [cutLength]).trans
    (cutLength_lt_total X c hlevel)

/-- A separating simple closed geodesic at the S42 spectral level has
length above the balanced-cut cutoff. -/
theorem separating_simpleGeodesic_length_gt (X : GenusTwo) (γ : SimpleGeodesic X.val)
    (hsep : ¬ IsPreconnected (Set.range γ.path)ᶜ) (hlevel : level ≤ lambda1 X.val) :
    cutLength < γ.length := by
  obtain ⟨K, _, _, hlength⟩ :=
    CoarseCompactReduction.Wave5.SeparatingCut.separatingCutReadout X γ hsep
  rw [← hlength]
  exact cutLength_lt_total X K hlevel

end Bolza.PaperSkeleton.KYGlobal.AnyCut

#print axioms Bolza.PaperSkeleton.KYGlobal.AnyCut.cutLength_lt_total
#print axioms Bolza.PaperSkeleton.KYGlobal.AnyCut.separating_length_gt

#print axioms Bolza.PaperSkeleton.KYGlobal.AnyCut.separating_simpleGeodesic_length_gt
