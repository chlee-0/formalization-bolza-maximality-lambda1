/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import TauCeti.AlgebraicGeometry.WeilDivisor.Order
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.EffectiveSubdivisor

open TauCeti.AlgebraicGeometry
open WeilDivisor

/-- An effective divisor contains an effective subdivisor of any
nonnegative degree up to its own. Repeated points are allowed. -/
theorem exists_of_degree_le {X : Type*} (D : WeilDivisor X) (n : ℕ)
    (hD : 0 ≤ D) (hn : (n : ℤ) ≤ degree D) :
    ∃ E : WeilDivisor X, 0 ≤ E ∧ E ≤ D ∧ degree E = (n : ℤ) := by
  induction n generalizing D with
  | zero =>
    exact ⟨0, le_rfl, hD, by simp⟩
  | succ n ih =>
    have hD0 : D ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hn
      omega
    obtain ⟨x, hx⟩ := exists_pos_coeff_of_ne_zero hD hD0
    have hrest : 0 ≤ D - ofPoint x := sub_ofPoint_nonneg hD hx
    have hdeg : (n : ℤ) ≤ degree (D - ofPoint x) := by
      rw [map_sub, degree_ofPoint]
      omega
    obtain ⟨E, hE, hle, hEdegree⟩ := ih (D - ofPoint x) hrest hdeg
    refine ⟨E + ofPoint x, add_nonneg hE (ofPoint_nonneg x), le_sub_iff_add_le.mp hle, ?_⟩
    rw [map_add, hEdegree, degree_ofPoint, Nat.cast_succ]

#print axioms exists_of_degree_le

end Bolza.PaperSkeleton.YangYau.EffectiveSubdivisor
