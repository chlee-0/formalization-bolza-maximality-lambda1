/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientOpen
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientOpen HyperellipticQuotientBranchChart HyperellipticQuotientSegmentCover
open Metric Set
open scoped UpperHalfPlane

variable {X : GenusTwo}

/-- The map from the native half-plane to the hyperelliptic quotient. -/
def projectCover (h : Hyperelliptic X) : ℍ → Space h := project h ∘ X.val.projection

theorem branch_value_chart (h : Hyperelliptic X) {v : Space h}
    (hv : v ∈ project h '' fixedPoints h) :
    ∃ z : ℍ, projectCover h z = v ∧ Nonempty (BranchChart h z) := by
  obtain ⟨p, hp, hpv⟩ := hv
  obtain ⟨z, hzp⟩ := projection_surjective X.val p
  refine ⟨z, (congrArg (project h) hzp).trans hpv, exists_branch_chart h z ?_⟩
  rw [hzp]
  exact hp

theorem projection_injOn_chart (h : Hyperelliptic X) (z : ℍ) (B : BranchChart h z) :
    Set.InjOn X.val.projection (ball z B.radius) := by
  letI := intrinsicFiniteMetric X.val
  intro u hu v hv he
  apply dist_eq_zero.mp
  rw [← B.native_dist u hu v hv, he, dist_self]

theorem projection_image_chart (h : Hyperelliptic X) (z : ℍ) (B : BranchChart h z) :
    X.val.projection '' ball z B.radius = nativeBall X.val (X.val.projection z) B.radius := by
  letI := intrinsicFiniteMetric X.val
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    change dist (X.val.projection w) (X.val.projection z) < B.radius
    rw [B.native_dist w hw z (Metric.mem_ball_self B.radius_pos)]
    exact Metric.mem_ball.mp hw
  · intro hx
    obtain ⟨w, hw, hd⟩ := exists_closest_lift X.val z x
    refine ⟨w, ?_, hw⟩
    change dist x (X.val.projection z) < B.radius at hx
    rw [Metric.mem_ball, dist_comm w z, ← hd, dist_comm (X.val.projection z) x]
    exact hx

/-- The model ball covers precisely the quotient ball of the same radius. -/
theorem projectCover_image_chart (h : Hyperelliptic X) (z : ℍ) (B : BranchChart h z) :
    projectCover h '' ball z B.radius = ball (projectCover h z) B.radius := by
  change (project h ∘ X.val.projection) '' ball z B.radius =
    ball (project h (X.val.projection z)) B.radius
  rw [Set.image_comp, projection_image_chart h z B, project_image_ball]

/-- Two model representatives give the same point exactly when they
differ by the local half-turn. -/
theorem projectCover_eq_iff (h : Hyperelliptic X) {z u v : ℍ} (B : BranchChart h z)
    (hu : u ∈ ball z B.radius) (hv : v ∈ ball z B.radius) :
    projectCover h u = projectCover h v ↔ v = u ∨ v = B.turn u := by
  change project h (X.val.projection u) = project h (X.val.projection v) ↔ _
  rw [project_eq, ← B.projects_turn]
  constructor
  · rintro (he | he)
    · exact Or.inl (projection_injOn_chart h z B hv hu he)
    · exact Or.inr (projection_injOn_chart h z B hv (turn_mem_ball h B hu) he)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The metric on the branch chart is the minimum of the two half-plane
distances to the antipodal representatives. -/
theorem dist_projectCover (h : Hyperelliptic X) {z u v : ℍ} (B : BranchChart h z)
    (hu : u ∈ ball z B.radius) (hv : v ∈ ball z B.radius) :
    dist (projectCover h u) (projectCover h v) =
      min (dist u v) (dist u (B.turn v)) := by
  change dist (project h (X.val.projection u)) (project h (X.val.projection v)) = _
  rw [dist_project, ← B.projects_turn, B.native_dist u hu v hv,
    B.native_dist u hu (B.turn v) (turn_mem_ball h B hv)]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchProjection
