/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitClosedPants
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitBalancedCut
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitTheta

open BranchMarks (quotientMap)
open ReferenceGenus (fixedGenusTwo)
open SlitSideSets (Trivialization uncutPreimage side)

/-- Both closed pieces of the marked cut are compact pairs of pants. -/
theorem pantsPieces (E : Trivialization)
    (hE : ∀ p : uncutPreimage, (E p).1.val = quotientMap p.val) :
    Theta.PantsPieces fixedGenusTwo (side E) := by
  intro b
  obtain ⟨F⟩ := SlitClosedPants.closedSide_homeomorphic E hE b
  obtain ⟨G⟩ := SlitSideTruncation.truncatedSide_pants E hE b
    (d := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨F.trans G⟩

/-- The fixed Bolza surface has a theta decomposition along the three
marked lifted slits, with the prescribed equal cuff lengths. -/
theorem exists_thetaDecomposition :
    Nonempty (Theta.ThetaDecomposition fixedGenusTwo BolzaFN.lengths) := by
  obtain ⟨c, hl, hd, hc⟩ := FixedCuffFamily.exists_reference_cuffs
  obtain ⟨E, hE, harea⟩ := SlitSideArea.exists_halfArea_sides
  let D : Geodesics.BalancedCut fixedGenusTwo.val := SlitBalancedCut.ofSheets c hd hc E hE harea
  have ht : D.count = 3 := rfl
  have hlen (i : Fin 3) : (D.curves (i.cast ht.symm)).length = BolzaFN.lengths.val i := hl i
  have hp : Theta.PantsPieces fixedGenusTwo D.side := pantsPieces E hE
  exact ⟨⟨D, ht, hlen, hp⟩⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitTheta
