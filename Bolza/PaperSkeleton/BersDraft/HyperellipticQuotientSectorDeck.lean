/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
public import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorDeck

open Model Hyperelliptic HyperellipticQuotientBranchChart HyperellipticQuotientBranchContinuation
open ClosedGeodesicsLoops Straightening.Simplicity
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The product of the half-turns upstairs covers the identity downstairs. -/
theorem exists_deck_of_turns {h : Hyperelliptic X} {z₁ z₂ : ℍ}
    (B₁ : BranchChart h z₁) (B₂ : BranchChart h z₂) :
    ∃ g : X.val.group, ∀ w : ℍ, (g : ℍ ≃ᵢ ℍ) w = B₂.turn (B₁.turn w) := by
  have hproj (w : ℍ) : X.val.projection (B₂.turn (B₁.turn w)) = X.val.projection w := by
    rw [B₂.projects_turn, B₁.projects_turn, h.ι_invol]
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X.val z₁ _).mp (hproj z₁).symm
  refine ⟨g, congrFun ((projection_covering X.val).eq_of_comp_eq
    (g₁ := fun w => (g : ℍ ≃ᵢ ℍ) w) (g₂ := fun w => B₂.turn (B₁.turn w))
    (g : ℍ ≃ᵢ ℍ).continuous (B₂.turn.continuous.comp B₁.turn.continuous)
    (funext fun w => (projection_invariant X.val g w).trans (hproj w).symm)
    z₁ hg)⟩

/-- A branch half-turn reverses arclength about the parameter of its center. -/
theorem turn_line_reflect {h : Hyperelliptic X} (G : ℝ → ℍ) (hG : Isometry G)
    (s : ℝ) (B : BranchChart h (G s)) (t : ℝ) :
    B.turn (G t) = G (2 * s - t) := by
  let A (u : ℝ) := G (s + u)
  have hA : Isometry A := Isometry.of_dist_eq fun v w => by
    change dist (G (s + v)) (G (s + w)) = dist v w
    rw [hG.dist_eq, Real.dist_eq, Real.dist_eq, show s + v - (s + w) = v - w by ring]
  have hA₀ : A 0 = G s := by simp only [A, add_zero]
  have he := turn_line_reverse B A hA hA₀ (t - s)
  change B.turn (G (s + (t - s))) = G (s + -(t - s)) at he
  rwa [show s + (t - s) = t by ring, show s + -(t - s) = 2 * s - t by ring] at he

/-- The ordered product translates the line from the first branch lift
through the second by twice their separation. -/
theorem exists_deck_shift {h : Hyperelliptic X} (G : ℝ → ℍ) (hG : Isometry G) {d : ℝ}
    (hd : 0 < d) (B₁ : BranchChart h (G 0)) (B₂ : BranchChart h (G d)) :
    ∃ g : X.val.group, (∀ w : ℍ, (g : ℍ ≃ᵢ ℍ) w = B₂.turn (B₁.turn w)) ∧ g ≠ 1 ∧
      ∀ t : ℝ, (g : ℍ ≃ᵢ ℍ) (G t) = G (t + 2 * d) := by
  obtain ⟨g, hg⟩ := exists_deck_of_turns B₁ B₂
  have hshift (t : ℝ) : (g : ℍ ≃ᵢ ℍ) (G t) = G (t + 2 * d) := by
    rw [hg, turn_line_reflect G hG 0 B₁, turn_line_reflect G hG d B₂]
    congr 1
    ring
  refine ⟨g, hg, ?_, hshift⟩
  intro he
  have hzero := hshift 0
  rw [he, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq, zero_add] at hzero
  exact (mul_pos zero_lt_two hd).ne' (hG.injective hzero).symm

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSectorDeck
