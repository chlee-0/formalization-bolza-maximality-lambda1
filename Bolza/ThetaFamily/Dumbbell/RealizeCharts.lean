/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Intrinsic
public import Bolza.ThetaFamily.Dumbbell.RealizeIntrinsic
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.ThetaFamily.AtlasMetric.ChainMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCharts

open scoped UpperHalfPlane ENNReal
open Filter Set Metric _root_.Topology
open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.ClosedGeodesicsLoops (projection_local_distance projection_continuous)
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric (chainDist_eq_chart_dist)
open ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Surface
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.Intrinsic
open ThetaFamily.Dumbbell.RealizeIntrinsic

/-- In source coordinates given by the supplied native projection, the map
is an ambient hyperbolic isometry into a chart of the sewn atlas. -/
def ProjectionChartIsometric (X : Surface) {l : Lengths} {t : Triple}
    (f : X.carrier → Dumbbell l t) : Prop :=
  ∀ z : ℍ, ∃ (j : (dumbbellAtlas l t).ι) (m : ℍ ≃ᵢ ℍ),
    ∀ᶠ w in 𝓝 z, f (X.projection w) ∈ (dumbbellAtlas l t).dom j ∧
      (dumbbellAtlas l t).chart j (f (X.projection w)) = m w

/-- The source projection charts suffice for DB3's local-to-intrinsic
comparison even when the source is an arbitrary supplied surface. -/
theorem isometric_of_projection_charts (X : Surface) (l : Lengths) (t : Triple)
    (f : X.carrier ≃ₜ Dumbbell l t) (hf : ProjectionChartIsometric X f) :
    Isometric X (dumbbellSurface l t) := by
  let A := dumbbellAtlas l t
  let E := dumbbellHomeomorph l t
  apply isometric_of_local_distance X (dumbbellSurface l t) (f.trans E.symm)
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨j, m, h⟩ := hf z
  have hz := h.self_of_nhds
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A j hz.1
  let V := chartPreimage A j (ball (A.chart j (f (X.projection z))) (R / 4))
  have hzV : f (X.projection z) ∈ V := ⟨hz.1, mem_ball_self (by positivity)⟩
  have hnear : ∀ᶠ w in 𝓝 z, f (X.projection w) ∈ V :=
    (((isOpen_chartPreimage A j isOpen_ball).preimage
      (f.continuous.comp (projection_continuous X))).mem_nhds hzV)
  obtain ⟨r, hr, hd⟩ := projection_local_distance X z
  obtain ⟨U, hU, hUo, hzU⟩ :=
    _root_.mem_nhds_iff.mp (h.and (hnear.and (ball_mem_nhds z hr)))
  have hImg := (projection_open X _ hUo).mem_nhds (mem_image_of_mem X.projection hzU)
  filter_upwards [hImg] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  have hw' := hU hw
  change @edist _ (intrinsicPseudoMetric (dumbbellSurface l t)).toEDist
      (E.symm (f (X.projection z))) (E.symm (f (X.projection w))) = _
  rw [dumbbell_intrinsic_eq, E.apply_symm_apply, E.apply_symm_apply,
    chainDist_eq_chart_dist A j _ hR hball hzV hw'.2.1, hz.2, hw'.1.2, m.dist_eq,
    hd z (mem_ball_self hr) w hw'.2.2, edist_dist]

end Bolza.ThetaFamily.Dumbbell.RealizeCharts
