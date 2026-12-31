/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.SpokeDevelop
public import Bolza.PeakTriple.SlopeTurns
public import Bolza.HyperellipticQuotientG9SeparatorDeckCommutator
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubledTrace
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.SpokeDoubledPeriod

open Set
open scoped UpperHalfPlane
open Bolza.PaperSkeleton.Model
open Bolza.PaperSkeleton.ClosedGeodesicsLoops (projection_continuous projection_invariant)
open Bolza.PaperSkeleton.BersDraft.Hyperelliptic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
open Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubledTrace
open Bolza.HyperellipticQuotientG9SeparatorDeckCommutator (BasedLift)
open Bolza.PeakTriple.SpokeDevelop (Edge)
open Bolza.PeakTriple.SlopeTurns (product_of_turns)

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- The two charts on one developed edge give the signed deck shift
along that same complete line. -/
theorem shift_of_edge_turns {u v : Space h} {a : BranchArc h u v} {p q : ℍ}
    (E : Edge a p q) (U : BranchChart h p) (V : BranchChart h q) :
    ∃ g : X.val.group, (g : ℍ ≃ᵢ ℍ) = V.turn * U.turn ∧
      ∀ t : ℝ, (g : ℍ ≃ᵢ ℍ) (E.line t) = E.line (t + 2 * a.length) := by
  obtain ⟨g, hg⟩ := product_of_turns U V
  let G (t : ℝ) := E.line (a.length + t)
  have hG : Isometry G := Isometry.of_dist_eq (fun t s => by
    change dist (E.line (a.length + t)) (E.line (a.length + s)) = dist t s
    rw [E.unit_speed.dist_eq, Real.dist_eq, Real.dist_eq,
      show a.length + t - (a.length + s) = t - s by ring])
  have hG₀ : G 0 = q := (congrArg E.line (add_zero a.length)).trans E.finish
  have ht (t : ℝ) : V.turn (E.line t) = E.line (2 * a.length - t) := by
    have he := turn_line_reverse V G hG hG₀ (t - a.length)
    change V.turn (E.line (a.length + (t - a.length))) =
      E.line (a.length + -(t - a.length)) at he
    rwa [show a.length + (t - a.length) = t by ring,
      show a.length + -(t - a.length) = 2 * a.length - t by ring] at he
  refine ⟨g, hg, fun t => ?_⟩
  rw [hg, IsometryEquiv.mul_apply, turn_line_reverse U E.line E.unit_speed E.start, ht]
  congr 1
  ring

/-- Double the actual developed branch edge. This is one embedded
period with the full native trace and the specified based deck motion. -/
theorem doubled_edge_period {u v : Space h} {a : BranchArc h u v} {p q : ℍ}
    (E : Edge a p q) (U : BranchChart h p) (V : BranchChart h q) :
    ∃ (g : X.val.group) (f : Path (X.val.projection p) (X.val.projection p)),
      (g : ℍ ≃ᵢ ℍ) = V.turn * U.turn ∧
      (∀ t : ℝ, (g : ℍ ≃ᵢ ℍ) (E.line t) = E.line (t + 2 * a.length)) ∧
      BasedLift f p g ∧ InjOn f {t | (t : ℝ) < 1} ∧
      range f = project h ⁻¹' range a.path := by
  obtain ⟨g, hg, hshift⟩ := shift_of_edge_turns E U V
  let F : Path (X.val.projection p) (X.val.projection q) :=
    ⟨⟨fun t => X.val.projection (E.line (a.length * (t : ℝ))),
      (projection_continuous X.val).comp
        (E.unit_speed.continuous.comp (continuous_const.mul continuous_subtypeVal))⟩,
      (by change X.val.projection (E.line (a.length * 0)) = _; rw [mul_zero, E.start]),
      (by change X.val.projection (E.line (a.length * 1)) = _; rw [mul_one, E.finish])⟩
  have hF (t : unitInterval) : project h (F t) = a.path t := E.projects t
  have hper : Function.Periodic (X.val.projection ∘ E.line) (2 * a.length) := by
    intro t
    change X.val.projection (E.line (t + 2 * a.length)) = X.val.projection (E.line t)
    rw [← hshift, projection_invariant]
  have hrev (t : ℝ) : h.ι (X.val.projection (E.line t)) = X.val.projection (E.line (-t)) :=
    (U.projects_turn (E.line t)).symm.trans
      (congrArg X.val.projection (turn_line_reverse U E.line E.unit_speed E.start t))
  obtain ⟨hsimple, htrace⟩ := branchArc_doubled_trace_and_simple h a F hF E.line (fun _ => rfl) hper hrev
  have hend : (g : ℍ ≃ᵢ ℍ) p = E.line (2 * a.length) :=
    (congrArg (g : ℍ ≃ᵢ ℍ) E.start.symm).trans (by simpa only [zero_add] using hshift 0)
  let P : Path p ((g : ℍ ≃ᵢ ℍ) p) :=
    ⟨⟨fun t => E.line (2 * a.length * (t : ℝ)),
      E.unit_speed.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩,
      (by change E.line (2 * a.length * 0) = p; rw [mul_zero, E.start]),
      (by change E.line (2 * a.length * 1) = (g : ℍ ≃ᵢ ℍ) p
          rw [mul_one]
          exact hend.symm)⟩
  let f := (P.map (projection_continuous X.val)).cast rfl (projection_invariant X.val g p).symm
  exact ⟨g, f, hg, hshift, ⟨P, fun _ => rfl⟩, hsimple, htrace⟩

end Bolza.PeakTriple.SpokeDoubledPeriod
