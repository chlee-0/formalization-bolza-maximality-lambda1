/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCollars
public import Bolza.PaperSkeleton.MetricPants.SeamCuffHalfLengths
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SignedCuffArcLengths

open Model Theta ClosedGeodesicsAxis HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open MetricPants.ActualCollars MetricPants.SeamCuffHalfLengths
open scoped UpperHalfPlane

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool}

def cuffPoint (q : Adjacent A b) (k : X.val.group) (t : ℝ) : ℍ :=
  (k : ℍ ≃ᵢ ℍ) (axisLift (A.axis q.val.1) t)

theorem distance_cuffPoint (q : Adjacent A b) (k : X.val.group) (s t : ℝ) :
    dist (cuffPoint q k s) (cuffPoint q k t) = l.val q.val.1 * |s - t| := by
  unfold cuffPoint
  rw [(k : ℍ ≃ᵢ ℍ).dist_eq, axisLift_dist, A.deck.length]

/-- Two consecutive portions of a whole signed cuff period account for
the prescribed native cuff length. The label retains its inward sign. -/
theorem signed_cuff_period_split_length (q : Adjacent A b) (k : X.val.group)
    {s t : ℝ} (hst : s ≤ t) (hts : t ≤ s + 1) :
    dist (cuffPoint q k s) (cuffPoint q k t) +
      dist (cuffPoint q k t) (cuffPoint q k (s + 1)) = l.val q.val.1 := by
  rw [distance_cuffPoint, distance_cuffPoint, abs_of_nonpos (sub_nonpos.mpr hst),
    abs_of_nonpos (sub_nonpos.mpr hts)]
  ring

/-- Common seam lengths and the two consecutive arcs of each actual
signed cuff period give the half-lengths of the two hexagons. -/
theorem hexagon_halves_of_signed_periods (H J : RightAngledHexagon) (q : Fin 3 ≃ Adjacent A b)
    (k : Fin 3 → X.val.group) (s t : Fin 3 → ℝ)
    (hst : ∀ i, s i ≤ t i) (hts : ∀ i, t i ≤ s i + 1)
    (hseams : ∀ i, H.length (seamIndex i) = J.length (seamIndex i))
    (hH : ∀ i, H.length (cuffIndex i) = dist (cuffPoint (q i) (k i) (s i)) (cuffPoint (q i) (k i) (t i)))
    (hJ : ∀ i, J.length (cuffIndex i) =
      dist (cuffPoint (q i) (k i) (t i)) (cuffPoint (q i) (k i) (s i + 1))) :
    ∀ i, H.length (cuffIndex i) = l.val (q i).val.1 / 2 ∧
      J.length (cuffIndex i) = l.val (q i).val.1 / 2 := by
  apply cuff_half_lengths_of_common_seams H J (fun i => l.val (q i).val.1) hseams
  intro i
  rw [hH i, hJ i]
  exact signed_cuff_period_split_length (q i) (k i) (hst i) (hts i)

end Bolza.PaperSkeleton.MetricPants.SignedCuffArcLengths
