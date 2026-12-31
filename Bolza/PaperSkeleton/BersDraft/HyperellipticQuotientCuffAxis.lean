/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchContinuation
public import Bolza.ThinBalancedCut.CuffGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientBranchChart HyperellipticQuotientBranchContinuation
open Bolza.ThinBalancedCut.CuffGeometry Bolza.ThinBalancedCut.SurfaceArea
open Bolza.ThinPartFermi Bolza.ThinPartUniformizingAction
open Set
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The complete unit-speed lift of the cuff based at its parameter `o`. -/
theorem exists_centered_cuff_axis (c : SimpleGeodesic X.val) (o : ℝ) :
    ∃ G : ℝ → ℍ, Isometry G ∧
      ∀ t : ℝ, X.val.projection (G (c.length * t)) = c.periodicExtension (o + t) := by
  obtain ⟨m, hm⟩ := exists_cuff_axis c
  let G (s : ℝ) := normalLift c.length m (0, o + s / c.length)
  have hG : Isometry G := Isometry.of_dist_eq fun s t => by
    change dist (nativeSL2 m (lift c.length (0, o + s / c.length)))
      (nativeSL2 m (lift c.length (0, o + t / c.length))) = dist s t
    rw [(nativeSL2 m).dist_eq, axis_distance, Real.dist_eq]
    congr 1
    field_simp [c.positive.ne'] <;> ring
  refine ⟨G, hG, fun t => ?_⟩
  change normalMap X.val c.length m (0, o + c.length * t / c.length) =
    c.periodicExtension (o + t)
  rw [show c.length * t / c.length = t by field_simp [c.positive.ne'], hm]

/-- A cuff through a fixed point is reflected in that point's arclength
parameter by the given involution. -/
theorem reflect_cuff (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) (t : ℝ) :
    h.ι (c.periodicExtension (o + t)) = c.periodicExtension (o + -t) := by
  obtain ⟨G, hG, hproj⟩ := exists_centered_cuff_axis c o
  have hz : X.val.projection (G 0) = c.periodicExtension o := by
    simpa only [mul_zero, add_zero] using hproj 0
  have hfixed : h.ι (c.periodicExtension o) = c.periodicExtension o := ho
  obtain ⟨B⟩ := exists_branch_chart h (G 0) (by rw [hz]; exact hfixed)
  rw [← hproj t, ← B.projects_turn, turn_line_reverse B G hG rfl,
    ← mul_neg, hproj]

/-- The complete developed cuff has the trace of the supplied closed path. -/
theorem range_periodic_cuff (c : SimpleGeodesic X.val) :
    range c.periodicExtension = range c.path := by
  obtain ⟨m, hm⟩ := exists_cuff_axis c
  simpa only [hm] using cuff_axis_range c m hm

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffAxis
