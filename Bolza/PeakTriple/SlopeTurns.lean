/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
public import Bolza.PaperSkeleton.Straightening.Simplicity
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SlopeTurns

open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Geodesics
open Bolza.PaperSkeleton.ClosedGeodesics
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_covering projection_invariant)
open Bolza.PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- Two lifts of the same hyperelliptic involution compose to a native deck motion. -/
theorem product_of_turns {z w : ℍ} (U : BranchChart h z) (V : BranchChart h w) :
    ∃ g : X.val.group, (g : ℍ ≃ᵢ ℍ) = V.turn * U.turn := by
  let f := V.turn * U.turn
  have hf (p : ℍ) : X.val.projection (f p) = X.val.projection p := by
    change X.val.projection (V.turn (U.turn p)) = X.val.projection p
    rw [V.projects_turn, U.projects_turn, h.ι_invol]
  obtain ⟨g, hg⟩ := (projection_eq_iff_deck X.val z (f z)).mp (hf z).symm
  have hp : X.val.projection ∘ (g : ℍ ≃ᵢ ℍ) = X.val.projection ∘ f := by
    funext p
    exact (projection_invariant X.val g p).trans (hf p).symm
  have he := (projection_covering X.val).eq_of_comp_eq
    (g : ℍ ≃ᵢ ℍ).continuous f.continuous hp z hg
  exact ⟨g, IsometryEquiv.ext (fun p => congrFun he p)⟩

/-- The endpoint turns on a half-period compose to the oriented period
of the very cuff whose periodic parametrization the line lifts. -/
theorem period_of_midpoint (c : SimpleGeodesic X.val) (G : ℝ → ℍ) (hG : Isometry G)
    (hproj : ∀ t : ℝ, X.val.projection (G (c.length * t)) = c.periodicExtension t)
    (s : ℝ) (U : BranchChart h (G s)) (V : BranchChart h (G (s + c.length / 2))) :
    ∃ g : X.val.group, g ≠ 1 ∧ (g : ℍ ≃ᵢ ℍ) = V.turn * U.turn ∧ Represents X.val g c.path := by
  obtain ⟨g, hg⟩ := product_of_turns U V
  have reverse (r : ℝ) (W : BranchChart h (G r)) (t : ℝ) :
      W.turn (G t) = G (2 * r - t) := by
    let F (v : ℝ) := G (r + v)
    have hF : Isometry F := Isometry.of_dist_eq (fun v w => by
      change dist (G (r + v)) (G (r + w)) = dist v w
      rw [hG.dist_eq]
      simp only [Real.dist_eq]
      congr 1
      ring)
    have hF0 : F 0 = G r := by simp [F]
    have he := turn_line_reverse W F hF hF0 (t - r)
    change W.turn (G (r + (t - r))) = G (r + -(t - r)) at he
    rw [show r + (t - r) = t by ring, show r + -(t - r) = 2 * r - t by ring] at he
    exact he
  have hshift (t : ℝ) : (g : ℍ ≃ᵢ ℍ) (G t) = G (t + c.length) := by
    rw [hg, IsometryEquiv.mul_apply, reverse s U, reverse (s + c.length / 2) V]
    congr 1
    ring
  refine ⟨g, ?_, hg, ?_⟩
  · intro he
    have hzero : G 0 = G (0 + c.length) := by
      simpa only [he, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hshift 0
    have hz := hG.injective hzero
    exact c.positive.ne' (by linarith only [hz])
  · let F : C(unitInterval, ℍ) := ⟨fun t => G (c.length * (t : ℝ)),
      hG.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩
    refine ⟨F, funext fun t => (hproj t).trans (c.agrees t), ?_⟩
    change G (c.length * 1) = (g : ℍ ≃ᵢ ℍ) (G (c.length * 0))
    rw [mul_one, mul_zero, hshift, zero_add]

/-- In the developed spoke triangle the two spokes are oriented away
from their common vertex. The slope oriented from the second endpoint
to the first is the first period times the inverse second period. -/
theorem third_slope {z p q : ℍ} (O : BranchChart h z) (P : BranchChart h p)
    (Q : BranchChart h q) (a b k : X.val.group)
    (ha : (a : ℍ ≃ᵢ ℍ) = P.turn * O.turn)
    (hb : (b : ℍ ≃ᵢ ℍ) = Q.turn * O.turn)
    (hk : (k : ℍ ≃ᵢ ℍ) = P.turn * Q.turn) :
    k = a * b⁻¹ := by
  have hinv {u : ℍ} (W : BranchChart h u) : W.turn⁻¹ = W.turn := by
    apply IsometryEquiv.ext
    intro v
    change W.turn.symm v = W.turn v
    apply W.turn.injective
    rw [W.turn.apply_symm_apply, W.involutive v]
  apply Subtype.ext
  change (k : ℍ ≃ᵢ ℍ) = (a : ℍ ≃ᵢ ℍ) * (b : ℍ ≃ᵢ ℍ)⁻¹
  rw [hk, ha, hb, mul_inv_rev, hinv O, hinv Q]
  calc
    P.turn * Q.turn = P.turn * (O.turn * O.turn⁻¹) * Q.turn := by rw [mul_inv_cancel, mul_one]
    _ = P.turn * O.turn * (O.turn * Q.turn) := by rw [hinv O] <;> group

end Bolza.PeakTriple.SlopeTurns
