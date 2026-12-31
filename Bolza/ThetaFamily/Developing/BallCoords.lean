/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.UniformCharts

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.BallCoords

open scoped UpperHalfPlane MatrixGroups
open Metric Set Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.Developing.UniformCharts
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
variable (A : MobiusAtlas.{u, v} X) {x : X} {r : ℝ}

/-- A positive motion of a ball chart remains a homeomorphism onto the
native ball centered at the transformed center. -/
def ballCoords (c : BallChart A x r) (a : SL(2, ℝ)) :
    atlasBall A x r ≃ₜ ball (nativeSL2 a (A.chart c.index x)) r := by
  let f : atlasBall A x r → ball (nativeSL2 a (A.chart c.index x)) r := fun y =>
    ⟨nativeSL2 a (A.chart c.index y), by
      apply Metric.mem_ball.mpr
      rw [(nativeSL2 a).dist_eq]
      exact Metric.mem_ball.mp (c.bijOn.mapsTo y.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      apply Subtype.ext
      exact c.bijOn.injOn p.property q.property ((nativeSL2 a).injective (congrArg Subtype.val h))
    · intro w
      have hw : (nativeSL2 a).symm w.val ∈ ball (A.chart c.index x) r := by
        apply Metric.mem_ball.mpr
        rw [← (nativeSL2 a).dist_eq, (nativeSL2 a).apply_symm_apply]
        exact Metric.mem_ball.mp w.property
      obtain ⟨y, hy, he⟩ := c.bijOn.surjOn hw
      refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
      change nativeSL2 a (A.chart c.index y) = w.val
      rw [he, (nativeSL2 a).apply_symm_apply]
  letI : MetricSpace X := chainMetric A
  have hi : Isometry f := Isometry.of_dist_eq fun p q => by
    change dist (nativeSL2 a (A.chart c.index p)) (nativeSL2 a (A.chart c.index q)) =
      dist p.val q.val
    rw [(nativeSL2 a).dist_eq, chainMetric_dist A, c.distance p p.property q q.property]
  exact (Equiv.ofBijective f hf).toHomeomorphOfIsInducing hi.isEmbedding.isInducing

theorem ballCoords_apply (c : BallChart A x r) (a : SL(2, ℝ)) (p : atlasBall A x r) :
    (ballCoords A c a p).val = nativeSL2 a (A.chart c.index p) := rfl

theorem base_mem_atlasBall (x : X) {r : ℝ} (hr : 0 < r) : x ∈ atlasBall A x r := by
  change chainDist A x x < r
  rwa [chainDist_self]

end Bolza.ThetaFamily.Developing.BallCoords
