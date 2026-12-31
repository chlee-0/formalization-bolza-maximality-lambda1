/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.MaximumThreshold
import Bolza.PaperSkeleton.BersDraft.Minimum
import Bolza.PaperSkeleton.GenusArea

/-!
# Pants existence and genus-two area

`PantsExistence` states that every genus-two surface has a pants decomposition.
At the threshold `L ≤ b X`, existence follows from the empty cost set having infimum zero.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.PantsExistence

open Minimum Maximum
open Bolza.PaperSkeleton.Model

/-- Every genus-two surface has a pants decomposition (classical; explicit premise). -/
def PantsExistence : Prop := ∀ X : GenusTwo, HasPants X

/-- Without a decomposition the cost set is empty. -/
theorem b_eq_zero_of_not_hasPants {X : GenusTwo} (h : ¬ HasPants X) : b X = 0 := by
  have hc : costs X = ∅ := by
    ext r
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, hl, -⟩
    exact h ⟨l, hl⟩
  simp [b, hc, Real.sInf_empty]

/-- A high surface has a pants decomposition; no premise is needed above `L`. -/
theorem hasPants_of_L_le_b {X : GenusTwo} (h : L ≤ b X) : HasPants X := by
  by_contra hX
  have := L_pos
  linarith [b_eq_zero_of_not_hasPants hX]

/-- The native area of a genus-two surface (Euler count of the actual CW structure). -/
theorem area_eq_four_pi (X : GenusTwo) : area X.val = 4 * Real.pi := by
  rw [GenusArea.area_of_genus X.val 2 X.property]
  norm_num

end Bolza.PaperSkeleton.BersDraft.PantsExistence
