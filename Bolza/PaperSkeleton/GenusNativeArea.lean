/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.GenusNativeCW
import Bolza.PaperSkeleton.GenusArea

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusNativeArea

open Model GenusNativeCW ThinPartEmbeddedCollar

/-- Area four-pi forces Euler count minus two in the native CW presentation. -/
theorem nativeCW_euler_of_area_eq_four_pi (X : Surface) (hArea : area X = 4 * Real.pi) :
    (Nat.card ((nativeCW X).cell 0) : ℤ) -
      Nat.card ((nativeCW X).cell 1) + Nat.card ((nativeCW X).cell 2) = -2 := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  rw [GenusArea.area_eq_native X,
    ThinPartCellAreaCount.quotient_area_nativeCW_counts X.group X.disjoint UpperHalfPlane.I]
    at hArea
  have hCount :
      (Nat.card ((nativeCW X).cell 1) : ℝ) - Nat.card ((nativeCW X).cell 0) - 1 = 2 := by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    calc
      _ = 4 * Real.pi := hArea
      _ = _ := by ring
  have hCountInt :
      (Nat.card ((nativeCW X).cell 1) : ℤ) - Nat.card ((nativeCW X).cell 0) - 1 = 2 := by
    exact_mod_cast hCount
  rw [nativeCW_two]
  omega

end Bolza.PaperSkeleton.GenusNativeArea
