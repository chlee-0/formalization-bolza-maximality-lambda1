/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
import Bolza.ThinPartNativeDirichlet
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientMetric
open scoped ENNReal UpperHalfPlane

/-- The native covering projection does not increase finite distance. -/
theorem projection_dist_le (X : Surface) (z w : ℍ) :
    letI := intrinsicFiniteMetric X
    dist (X.projection z) (X.projection w) ≤ dist z w := by
  have hle : intrinsicEDist X (X.projection z) (X.projection w) ≤ edist z w := by
    rw [intrinsicEDist_projection]
    exact (iInf_le (fun g : X.group => edist z ((g : ℍ ≃ᵢ ℍ) w)) 1).trans_eq (by simp)
  have hreal := ENNReal.toReal_mono (edist_lt_top z w).ne hle
  change (intrinsicEDist X (X.projection z) (X.projection w)).toReal ≤ dist z w
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hreal

/-- Hold the first lift fixed and choose a lift of the second point
that attains the native distance upstairs. -/
theorem exists_closest_lift (X : Surface) (z : ℍ) (b : X.carrier) :
    letI := intrinsicFiniteMetric X
    ∃ w : ℍ, X.projection w = b ∧ dist (X.projection z) b = dist z w := by
  letI := intrinsicFiniteMetric X
  obtain ⟨v, rfl⟩ := projection_surjective X b
  obtain ⟨g, hmin⟩ := ThinPartNativeDirichlet.closest_orbit X.group X.disjoint v z
  let w := (g : ℍ ≃ᵢ ℍ) v
  refine ⟨w, PaperSkeleton.ClosedGeodesicsLoops.projection_invariant X g v, ?_⟩
  have he : intrinsicEDist X (X.projection z) (X.projection v) = edist z w := by
    rw [intrinsicEDist_projection]
    refine le_antisymm (iInf_le _ g) (le_iInf fun k => ?_)
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hmin k)
  change (intrinsicEDist X (X.projection z) (X.projection v)).toReal = dist z w
  rw [he, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- If the two legs realize native distance and their splice realizes
native distance, their lifted splice realizes distance as well. -/
theorem lifted_splice_realizes (X : Surface) (a p b : ℍ) :
    letI := intrinsicFiniteMetric X
    dist (X.projection a) (X.projection p) = dist a p →
    dist (X.projection p) (X.projection b) = dist p b →
    dist (X.projection a) (X.projection b) =
      dist (X.projection a) (X.projection p) + dist (X.projection p) (X.projection b) →
    dist a b = dist a p + dist p b := by
  letI := intrinsicFiniteMetric X
  intro ha hb hsplice
  refine le_antisymm (dist_triangle a p b) ?_
  rw [← ha, ← hb, ← hsplice]
  exact projection_dist_le X a b

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover
