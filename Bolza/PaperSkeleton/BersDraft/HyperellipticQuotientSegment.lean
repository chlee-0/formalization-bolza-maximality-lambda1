/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
public import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientMetric
open scoped ENNReal

/-- A path whose subsegments realize the native distance at constant speed. -/
structure MinimizingSegment (X : Surface) (a b : X.carrier) where
  path : Path a b
  distance : letI := intrinsicFiniteMetric X
    ∀ s t : unitInterval, dist (path s) (path t) = dist a b * |(s : ℝ) - t|

/-- A subsegment bound with the endpoint distance as speed forces equality. -/
theorem dist_eq_of_endpoint_bounds {Y : Type*} [MetricSpace Y] (f : unitInterval → Y)
    (hbound : ∀ s t : unitInterval, dist (f s) (f t) ≤ dist (f 0) (f 1) * |(s : ℝ) - t|) :
    ∀ s t : unitInterval, dist (f s) (f t) = dist (f 0) (f 1) * |(s : ℝ) - t| := by
  have hordered (s t : unitInterval) (hst : s ≤ t) :
      dist (f s) (f t) = dist (f 0) (f 1) * |(s : ℝ) - t| := by
    have htri := dist_triangle4 (f 0) (f s) (f t) (f 1)
    have hs := hbound 0 s
    have ht := hbound t 1
    change dist (f 0) (f s) ≤ dist (f 0) (f 1) * |(0 : ℝ) - s| at hs
    change dist (f t) (f 1) ≤ dist (f 0) (f 1) * |(t : ℝ) - 1| at ht
    rw [zero_sub, abs_neg, abs_of_nonneg s.property.1] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)] at ht
    apply le_antisymm (hbound s t)
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t from hst))]
    nlinarith only [htri, hs, ht]
  intro s t
  rcases le_total s t with hst | hts
  · exact hordered s t hst
  · rw [dist_comm (f s) (f t), abs_sub_comm (s : ℝ) t]
    exact hordered t s hts

theorem dist_from_start {X : Surface} {a b : X.carrier} (S : MinimizingSegment X a b)
    (t : unitInterval) :
    letI := intrinsicFiniteMetric X
    dist a (S.path t) = dist a b * (t : ℝ) := by
  letI := intrinsicFiniteMetric X
  have he := S.distance 0 t
  rw [S.path.source] at he
  change dist a (S.path t) = dist a b * |(0 : ℝ) - t| at he
  simpa only [zero_sub, abs_neg, abs_of_nonneg t.property.1] using he

theorem dist_to_end {X : Surface} {a b : X.carrier} (S : MinimizingSegment X a b)
    (t : unitInterval) :
    letI := intrinsicFiniteMetric X
    dist (S.path t) b = dist a b * (1 - (t : ℝ)) := by
  letI := intrinsicFiniteMetric X
  have he := S.distance t 1
  rw [S.path.target] at he
  change dist (S.path t) b = dist a b * |(t : ℝ) - 1| at he
  simpa only [abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_sub_comm (t : ℝ) 1] using he

theorem segment_between {X : Surface} {a b : X.carrier} (S : MinimizingSegment X a b)
    (t : unitInterval) :
    intrinsicEDist X a b = intrinsicEDist X a (S.path t) + intrinsicEDist X (S.path t) b := by
  letI := intrinsicFiniteMetric X
  have he (x y : X.carrier) : intrinsicEDist X x y = ENNReal.ofReal (dist x y) :=
    (edist_intrinsicFiniteMetric X x y).symm.trans (edist_dist x y)
  have hsum : dist a b = dist a (S.path t) + dist (S.path t) b := by
    rw [dist_from_start S, dist_to_end S]
    ring
  rw [he a b, he a (S.path t), he (S.path t) b, hsum,
    ENNReal.ofReal_add dist_nonneg dist_nonneg]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
