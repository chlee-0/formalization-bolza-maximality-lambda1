/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineContinuation
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLiftedContinuation

open PaperSkeleton.Model HyperellipticQuotientMetric HyperellipticQuotientSegmentCover
open HyperellipticQuotientLineContinuation
open scoped UpperHalfPlane

/-- The lifted legs of a distance-realizing splice on the surface continue
along a single half-plane geodesic. The lifts use the same representative
at the splice point and realize the distances on the individual legs. -/
theorem lifted_splice_forces_continuation (X : Surface) {G H : ℝ → ℍ}
    (hG : Isometry G) (hH : Isometry H) (h0 : G 0 = H 0)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    letI := intrinsicFiniteMetric X
    dist (X.projection (G s)) (X.projection (G 0)) = dist (G s) (G 0) →
    dist (X.projection (G 0)) (X.projection (H t)) = dist (G 0) (H t) →
    dist (X.projection (G s)) (X.projection (H t)) =
      dist (X.projection (G s)) (X.projection (G 0)) +
        dist (X.projection (G 0)) (X.projection (H t)) →
    G = H ∨ G = (fun u : ℝ => H (-u)) := by
  letI := intrinsicFiniteMetric X
  intro ha hb hsplice
  have he := lifted_splice_realizes X (G s) (G 0) (H t) ha hb hsplice
  rw [dist_comm (G s) (G 0)] at he
  exact line_continuation_of_dist_add hG hH h0 hs ht he

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLiftedContinuation
