/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Geodesics

noncomputable section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.ContactReduction

open Set PaperSkeleton.Model PaperSkeleton.Geodesics

/-- Native compatibility of the one-geodesic separating cut with the
balanced trial bound. The two complementary sides must have area 2π. -/
def SeparatingCutReadout (Y : GenusTwo) : Prop :=
  ∀ c : SimpleGeodesic Y.val, ¬ IsPreconnected (range c.path)ᶜ →
    ∃ K : BalancedCut Y.val, K.count = 1 ∧
      (⋃ i, range (K.curves i).path) = range c.path ∧ K.total = c.length

end Bolza.CoarseCompactReduction.ContactReduction
