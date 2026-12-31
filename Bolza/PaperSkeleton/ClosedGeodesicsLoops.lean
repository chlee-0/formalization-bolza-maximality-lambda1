/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesics
public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsLoops

open Model ClosedGeodesics Topology Set
open scoped UpperHalfPlane ENNReal
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartIsometryAnalytic
open ThinPartAmbientLengthMetric

theorem projection_continuous (X : Surface) : Continuous X.projection := by
  have he : X.projection = X.quotient ∘ ambientProjection X.group :=
    funext (fun z => (X.projection_eq z).symm)
  rw [he]
  exact X.quotient.continuous.comp (ambientProjection_continuous X.group)

theorem projection_covering (X : Surface) : IsCoveringMap X.projection := by
  have he : X.projection = X.quotient ∘ ambientProjection X.group :=
    funext (fun z => (X.projection_eq z).symm)
  rw [he]
  exact (ThinPartAmbientCharts.projection_covering X.group X.disjoint).homeomorph_comp X.quotient

theorem projection_invariant (X : Surface) (g : X.group) (z : ℍ) :
    X.projection ((g : ℍ ≃ᵢ ℍ) z) = X.projection z := by
  rw [← X.projection_eq ((g : ℍ ≃ᵢ ℍ) z), ← X.projection_eq z,
    ThinPartAmbientCharts.projection_invariant]

theorem projection_variation (X : Surface) {x : X.carrier} (q : Path x x)
    (G : C(unitInterval, ℍ)) (hG : X.projection ∘ G = q) :
    variation X q = eVariationOn G univ := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have he : X.quotient ∘ (ambientProjection X.group ∘ G) = q :=
    funext (fun t => (X.projection_eq _).trans (congrFun hG t))
  have hvar := ThinPartSourceThin.variation_isometry X.quotient
    (SystoleGeodesic.SurfaceMetric.quotient_isometry X) (ambientProjection X.group ∘ G)
  rw [he] at hvar
  exact hvar.trans (projection_variation_eq X.group X.disjoint (groups_analytic X.group) G)

theorem projection_local_distance (X : Surface) (z : ℍ) :
    ∃ r > 0, ∀ u ∈ Metric.ball z r, ∀ v ∈ Metric.ball z r,
      @edist X.carrier (intrinsicPseudoMetric X).toEDist
        (X.projection u) (X.projection v) = edist u v := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  obtain ⟨r, hr, hd⟩ := ThinPartAmbientLengthMetric.projection_local_distance
    X.group X.disjoint (groups_analytic X.group) z
  have hX : Isometry X.quotient := SystoleGeodesic.SurfaceMetric.quotient_isometry X
  refine ⟨r, hr, fun u hu v hv => ?_⟩
  let d := @edist X.carrier (intrinsicPseudoMetric X).toEDist
  calc
    d (X.projection u) (X.projection v) =
        d (X.quotient (ambientProjection X.group u)) (X.quotient (ambientProjection X.group v)) :=
      congrArg₂ d (X.projection_eq u).symm (X.projection_eq v).symm
    _ = edist (ambientProjection X.group u) (ambientProjection X.group v) :=
      hX.edist_eq _ _
    _ = edist u v := hd u hu v hv

/-- The G2a lift argument retains the prescribed deck element at the endpoint. -/
theorem variation_lower_of_represents (X : Surface) (g : X.group) {x : X.carrier}
    (q : Path x x) (hq : Represents X g q) :
    ENNReal.ofReal (translationLength X g) ≤ variation X q := by
  obtain ⟨G, hG, he⟩ := hq
  rw [projection_variation X q G hG]
  calc
    ENNReal.ofReal (translationLength X g) ≤ edist (G 0) (G 1) := by
      rw [he, edist_dist]
      exact ENNReal.ofReal_le_ofReal (translationLength_le X g (G 0))
    _ ≤ eVariationOn G univ := eVariationOn.edist_le G (mem_univ _) (mem_univ _)

end Bolza.PaperSkeleton.ClosedGeodesicsLoops
