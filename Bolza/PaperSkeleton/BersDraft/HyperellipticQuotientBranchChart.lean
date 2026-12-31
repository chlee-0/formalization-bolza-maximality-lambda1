/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchLift
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientMetric HyperellipticQuotientBranchLift
open Metric Set
open scoped UpperHalfPlane ENNReal

variable {X : GenusTwo}

/-- A branch chart given by an actual ball in the half-plane cover.
The two representatives are related by an isometric involution fixing
the centre, with the radial half-turn law on the chart ball. -/
structure BranchChart (h : Hyperelliptic X) (z : ℍ) where
  radius : ℝ
  radius_pos : 0 < radius
  turn : ℍ ≃ᵢ ℍ
  center_fixed : turn z = z
  involutive : Function.Involutive turn
  projects_turn : ∀ w, X.val.projection (turn w) = h.ι (X.val.projection w)
  native_dist : letI := intrinsicFiniteMetric X.val
    ∀ u ∈ ball z radius, ∀ v ∈ ball z radius,
      dist (X.val.projection u) (X.val.projection v) = dist u v
  distance_to_turn : ∀ w ∈ ball z radius, dist w (turn w) = 2 * dist z w

theorem turn_mem_ball (h : Hyperelliptic X) {z w : ℍ}
    (B : BranchChart h z) (hw : w ∈ ball z B.radius) : B.turn w ∈ ball z B.radius := by
  change dist (B.turn w) z < B.radius
  simpa only [B.center_fixed, Metric.mem_ball] using
    (B.turn.dist_eq w z).trans_lt (Metric.mem_ball.mp hw)

private theorem projection_local_finite_distance (X : Surface) (z : ℍ) :
    letI := intrinsicFiniteMetric X
    ∃ r > 0, ∀ u ∈ ball z r, ∀ v ∈ ball z r,
      dist (X.projection u) (X.projection v) = dist u v := by
  letI := intrinsicFiniteMetric X
  obtain ⟨r, hr, hd⟩ := PaperSkeleton.ClosedGeodesicsLoops.projection_local_distance X z
  refine ⟨r, hr, fun u hu v hv => ?_⟩
  have he : intrinsicEDist X (X.projection u) (X.projection v) = edist u v := hd u hu v hv
  change (intrinsicEDist X (X.projection u) (X.projection v)).toReal = dist u v
  rw [he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

theorem exists_branch_chart (h : Hyperelliptic X) (z : ℍ)
    (hz : h.ι (X.val.projection z) = X.val.projection z) : Nonempty (BranchChart h z) := by
  letI := intrinsicFiniteMetric X.val
  obtain ⟨g, hgz, hginv, hproj⟩ := exists_fixing_isometric_lift h z hz
  obtain ⟨r₀, hr₀, hd⟩ := projection_local_finite_distance X.val z
  obtain ⟨δ, hδ, hturn⟩ := finite_halfTurn_radius h (X.val.projection z) hz
  let r := min r₀ δ
  have hr : 0 < r := lt_min hr₀ hδ
  have hdist (u : ℍ) (hu : u ∈ ball z r) (v : ℍ) (hv : v ∈ ball z r) :
      dist (X.val.projection u) (X.val.projection v) = dist u v :=
    hd u ((Metric.mem_ball.mp hu).trans_le (min_le_left r₀ δ))
      v ((Metric.mem_ball.mp hv).trans_le (min_le_left r₀ δ))
  refine ⟨⟨r, hr, g, hgz, hginv, hproj, hdist, fun w hw => ?_⟩⟩
  have hgw : g w ∈ ball z r := by
    change dist (g w) z < r
    simpa only [hgz] using (g.dist_eq w z).trans_lt (Metric.mem_ball.mp hw)
  have hrad := hdist z (Metric.mem_ball_self hr) w hw
  have hnear : dist (X.val.projection z) (X.val.projection w) < δ := by
    rw [hrad, dist_comm z w]
    exact (Metric.mem_ball.mp hw).trans_le (min_le_right r₀ δ)
  rw [← hdist w hw (g w) hgw, hproj, hturn _ hnear, hrad]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
