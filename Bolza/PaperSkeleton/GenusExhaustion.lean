/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.AllGenera
import Bolza.PaperSkeleton.GenusCWInvariance
import Bolza.PaperSkeleton.GenusNativeCount
import Bolza.PaperSkeleton.GenusNativeArea

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusExhaustion

open Model GenusNativeCW ThinPartEmbeddedCollar

private theorem hasGenus_of_nativeCW_count (X : Surface) (g : ℕ)
    (hCount : (Nat.card ((nativeCW X).cell 0) : ℤ) -
      Nat.card ((nativeCW X).cell 1) + Nat.card ((nativeCW X).cell 2) = 2 - 2 * (g : ℤ)) :
    HasGenus X g := by
  intro Y _ e K hFinite hEmpty
  letI hausdorffQuotient : T2Space (Ambient X.group) := X.quotient.isEmbedding.t2Space
  exact (GenusCWInvariance.euler_count_eq (e.trans X.quotient.symm) K (nativeCW X)
    hFinite hEmpty (nativeCW_finite X) (nativeCW_empty X)).trans hCount

/-- Every supplied oriented hyperbolic surface has an Euler genus. -/
theorem genusExhaustion : AllGenera.GenusExhaustion := by
  intro X
  obtain ⟨g, hg⟩ := GenusNativeCount.exists_nativeCW_euler_genus X
  exact ⟨g, hasGenus_of_nativeCW_count X g hg⟩

/-- A supplied surface of area four-pi has genus two. -/
theorem hasGenusTwo_of_area_eq_four_pi (X : Surface) (hArea : area X = 4 * Real.pi) :
    HasGenus X 2 := by
  apply hasGenus_of_nativeCW_count X 2
  calc
    _ = (-2 : ℤ) := GenusNativeArea.nativeCW_euler_of_area_eq_four_pi X hArea
    _ = _ := by norm_num

end Bolza.PaperSkeleton.GenusExhaustion
