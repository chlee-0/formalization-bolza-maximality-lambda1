/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientDistance
public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientDistance
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartIsometryAnalytic
open ThinPartAmbientLengthMetric
open scoped ENNReal UpperHalfPlane

/-- The native distance is the infimum over deck translates of a lift.
This formula also gives the starting point for finding a minimizing lift. -/
theorem intrinsicEDist_projection (X : Surface) (z w : ℍ) :
    intrinsicEDist X (X.projection z) (X.projection w) =
      ⨅ g : X.group, edist z ((g : ℍ ≃ᵢ ℍ) w) := by
  let ha := groups_analytic X.group
  have hq : @Isometry (Ambient X.group) X.carrier
      (emetric X.group X.disjoint ha).toPseudoEMetricSpace (intrinsicPseudoMetric X)
      X.quotient :=
    PaperSkeleton.SystoleGeodesic.SurfaceMetric.quotient_isometry X
  calc
    intrinsicEDist X (X.projection z) (X.projection w) =
        intrinsicEDist X (X.quotient (ambientProjection X.group z))
          (X.quotient (ambientProjection X.group w)) :=
      congrArg₂ (intrinsicEDist X) (X.projection_eq z).symm (X.projection_eq w).symm
    _ = @edist (Ambient X.group) (emetric X.group X.disjoint ha).toPseudoEMetricSpace.toEDist
        (ambientProjection X.group z) (ambientProjection X.group w) :=
      hq (ambientProjection X.group z) (ambientProjection X.group w)
    _ = _ := projection_edist X.group X.disjoint ha z w

theorem intrinsicEDist_ne_top (X : Surface) (x y : X.carrier) :
    intrinsicEDist X x y ≠ ⊤ := by
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  rw [intrinsicEDist_projection]
  exact ((iInf_le (fun g : X.group => edist z ((g : ℍ ≃ᵢ ℍ) w)) 1).trans_lt
    (edist_lt_top z _)).ne

/-- Finite native distance, with the topology of the supplied surface. -/
@[instance_reducible]
def intrinsicFiniteMetric (X : Surface) : MetricSpace X.carrier := by
  letI : EMetricSpace X.carrier := intrinsicMetric X
  exact EMetricSpace.toMetricSpace (intrinsicEDist_ne_top X)

theorem edist_intrinsicFiniteMetric (X : Surface) (x y : X.carrier) :
    letI := intrinsicFiniteMetric X
    edist x y = intrinsicEDist X x y :=
  rfl

variable {X : GenusTwo}

theorem quotientEDist_ne_top (h : Hyperelliptic X) (u v : Space h) :
    quotientEDist h u v ≠ ⊤ := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change min (intrinsicEDist X.val x y) (intrinsicEDist X.val x (h.ι y)) ≠ ⊤
  exact ((min_le_left _ _).trans_lt (lt_top_iff_ne_top.mpr (intrinsicEDist_ne_top X.val x y))).ne

/-- The quotient metric has the extended distance proved in unit 1. -/
instance quotientMetric (h : Hyperelliptic X) : MetricSpace (Space h) := by
  letI quotientEMetric : EMetricSpace (Space h) :=
    { edist := quotientEDist h
      edist_self := fun u => (quotientEDist_eq_zero h u u).2 rfl
      edist_comm := quotientEDist_comm h
      edist_triangle := quotientEDist_triangle h
      eq_of_edist_eq_zero := fun hzero => (quotientEDist_eq_zero h _ _).1 hzero }
  exact EMetricSpace.toMetricSpace (quotientEDist_ne_top h)

/-- Select the topology induced by the orbit metric on this orbit type. -/
instance (priority := 1100) quotientMetricTopology (h : Hyperelliptic X) :
    TopologicalSpace (Space h) :=
  (quotientMetric h).toUniformSpace.toTopologicalSpace

theorem edist_eq_quotientEDist (h : Hyperelliptic X) (u v : Space h) :
    edist u v = quotientEDist h u v :=
  rfl

theorem dist_project (h : Hyperelliptic X) (x y : X.val.carrier) :
    letI := intrinsicFiniteMetric X.val
    dist (project h x) (project h y) = min (dist x y) (dist x (h.ι y)) := by
  change (quotientEDist h (project h x) (project h y)).toReal =
    min (intrinsicEDist X.val x y).toReal (intrinsicEDist X.val x (h.ι y)).toReal
  rw [quotientEDist_project]
  rcases le_total (intrinsicEDist X.val x y) (intrinsicEDist X.val x (h.ι y)) with hle | hle
  · rw [min_eq_left hle, min_eq_left (ENNReal.toReal_mono (intrinsicEDist_ne_top X.val x (h.ι y)) hle)]
  · rw [min_eq_right hle, min_eq_right (ENNReal.toReal_mono (intrinsicEDist_ne_top X.val x y) hle)]

theorem intrinsic_dist_ι (h : Hyperelliptic X) (x y : X.val.carrier) :
    letI := intrinsicFiniteMetric X.val
    dist (h.ι x) (h.ι y) = dist x y :=
  congrArg ENNReal.toReal (h.ι_isometry x y)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientMetric
