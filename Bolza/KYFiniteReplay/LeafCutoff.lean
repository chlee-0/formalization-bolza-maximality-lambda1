/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace Bolza.KYFiniteReplay.LeafCutoff

/-- Common normalized upper bound in the order-15 and order-22 cutoff exports. -/
def upper : ℚ := -56294995343 / 2 ^ 49

theorem upper_lt_cutoff : upper < -1 / 10000 := by
  norm_num [upper]

theorem cutoff_le_next : (-1 / 10000 : ℚ) ≤ upper + 1 / 2 ^ 49 := by
  norm_num [upper]

end Bolza.KYFiniteReplay.LeafCutoff

#print axioms Bolza.KYFiniteReplay.LeafCutoff.upper_lt_cutoff
#print axioms Bolza.KYFiniteReplay.LeafCutoff.cutoff_le_next
