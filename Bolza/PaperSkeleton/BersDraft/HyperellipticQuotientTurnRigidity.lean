/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
import Bolza.ThinPartFanTriangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnRigidity

open scoped UpperHalfPlane
open Model Hyperelliptic HyperellipticQuotientBranchChart
open HyperellipticQuotientBranchContinuation

/-- A lifted branch half-turn fixes only the lift ruling its chart.
Every other point lies on a line reversed about the center. -/
theorem turn_fixed_eq_center {X : GenusTwo} {h : Hyperelliptic X} {z w : ℍ}
    (B : BranchChart h z) (hw : B.turn w = w) : w = z := by
  obtain ⟨G, s, t, hG, _, hs, ht, _, _⟩ := ThinPartFanTriangles.pair_ordered_line z w
  let L (r : ℝ) := G (s + r)
  have hL : Isometry L := Isometry.of_dist_eq fun a b => by
    change dist (G (s + a)) (G (s + b)) = dist a b
    rw [hG.dist_eq, Real.dist_eq, Real.dist_eq,
      show s + a - (s + b) = a - b by ring]
  have hL₀ : L 0 = z := by simpa only [L, add_zero] using hs
  have hLt : L (t - s) = w := by
    change G (s + (t - s)) = w
    rw [show s + (t - s) = t by ring, ht]
  have he := turn_line_reverse B L hL hL₀ (t - s)
  rw [hLt, hw] at he
  have he' : t - s = -(t - s) := hL.injective (hLt.trans he)
  have hz : t - s = 0 := by linarith only [he']
  exact hLt.symm.trans (by rwa [hz])

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientTurnRigidity
