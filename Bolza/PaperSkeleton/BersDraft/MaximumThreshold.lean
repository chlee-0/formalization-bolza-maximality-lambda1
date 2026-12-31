/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.Maximum

def L : ℝ := 2 * Real.arcosh (467 / 100)

theorem L_pos : 0 < L := by
  unfold L
  exact mul_pos zero_lt_two (Real.arcosh_pos (by norm_num : (1 : ℝ) < 467 / 100))

end Bolza.PaperSkeleton.BersDraft.Maximum
