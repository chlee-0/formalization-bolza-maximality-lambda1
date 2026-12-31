/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegment
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentVariation

open PaperSkeleton.Model HyperellipticQuotientMetric HyperellipticQuotientSegment
open ThinPartEmbeddedCollar ThinPartIsometryAnalytic ThinPartAmbientLengthMetric
open Set
open scoped UpperHalfPlane ENNReal NNReal

private theorem unitInterval_variation_le :
    eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := by
  let f : unitInterval → ℝ := Subtype.val
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
  have he := ThinPartSourceThin.variation_isometry f hf (id : unitInterval → unitInterval)
  have hc := eVariationOn.comp_le_of_monotoneOn (s := Icc (0 : ℝ) 1) (t := univ)
    (id : ℝ → ℝ) f (fun _ _ _ _ h => h) (fun x _ => x.property)
  rw [Function.id_comp, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one] at hc
  rw [Function.comp_id] at he
  exact he.symm.trans_le hc

theorem segment_variation_le {X : Surface} {a b : X.carrier} (S : MinimizingSegment X a b) :
    letI := intrinsicFiniteMetric X
    eVariationOn S.path univ ≤ ENNReal.ofReal (dist a b) := by
  letI := intrinsicFiniteMetric X
  let K : ℝ≥0 := ⟨dist a b, dist_nonneg⟩
  have hL : LipschitzWith K S.path := LipschitzWith.of_dist_le_mul fun s t => by
    change dist (S.path s) (S.path t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
    rw [Real.dist_eq]
    exact (S.distance s t).le
  have he := hL.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ (id : unitInterval → unitInterval) univ)
  rw [Function.comp_id] at he
  change eVariationOn S.path univ ≤ ENNReal.ofReal (K : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  calc
    eVariationOn S.path univ ≤ (K : ℝ≥0∞) * eVariationOn (id : unitInterval → unitInterval) univ := he
    _ ≤ (K : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left unitInterval_variation_le zero_le
    _ = (K : ℝ≥0∞) := mul_one _

/-- Every continuous lift of a minimizing segment has variation at most
the distance of its two downstairs endpoints. -/
theorem segment_lift_variation_le {X : Surface} {a b : X.carrier}
    (S : MinimizingSegment X a b) (G : C(unitInterval, ℍ))
    (hG : ∀ t, X.projection (G t) = S.path t) :
    letI := intrinsicFiniteMetric X
    eVariationOn G univ ≤ ENNReal.ofReal (dist a b) := by
  let ha := groups_analytic X.group
  letI := emetric X.group X.disjoint ha
  letI := intrinsicFiniteMetric X
  have hq : Isometry X.quotient := PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  have he : X.quotient ∘ (ambientProjection X.group ∘ G) = S.path := by
    funext t
    exact (X.projection_eq (G t)).trans (hG t)
  have hv := ThinPartSourceThin.variation_isometry X.quotient hq (ambientProjection X.group ∘ G)
  rw [he] at hv
  exact (hv.trans (projection_variation_eq X.group X.disjoint ha G)).symm.trans_le
    (segment_variation_le S)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentVariation
