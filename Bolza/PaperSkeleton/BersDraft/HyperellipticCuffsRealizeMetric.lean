/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCharts
import all Bolza.ThetaFamily.Dumbbell.RealizeIntrinsic
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.ThetaFamily.AtlasMetric.ChainMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsRealizeMetric

open scoped UpperHalfPlane ENNReal
open Filter Set Metric _root_.Topology
open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.IsometricLift (exists_liftHomeomorph)
open PaperSkeleton.ClosedGeodesicsLoops (projection_local_distance projection_continuous)
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open ThetaFamily.AtlasMetric.ChainCharts ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric (chainDist_eq_chart_dist)
open ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Surface
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.Intrinsic
open ThetaFamily.Dumbbell.RealizeCharts ThetaFamily.Dumbbell.RealizeIntrinsic

private theorem isometry_of_local_distance (X Y : Surface) (F : X.carrier ≃ₜ Y.carrier)
    (hF : ∀ x, ∀ᶠ y in 𝓝 x,
      @edist _ (intrinsicPseudoMetric Y).toEDist (F x) (F y) =
        @edist _ (intrinsicPseudoMetric X).toEDist x y) :
    @Isometry X.carrier Y.carrier (intrinsicPseudoMetric X) (intrinsicPseudoMetric Y) F := by
  let a := UpperHalfPlane.I
  obtain ⟨b, hb⟩ := projection_surjective Y (F (X.projection a))
  obtain ⟨g, _, hg, hk⟩ := exists_liftHomeomorph X Y F a b hb.symm
  have hgi := lift_isometry_of_local_distance g (lift_local_distance X Y F hF g hg)
  have hginv : Isometry g.symm := by
    intro z w
    simpa only [g.apply_symm_apply] using (hgi.edist_eq (g.symm z) (g.symm w)).symm
  intro x y
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨w, rfl⟩ := projection_surjective X y
  apply le_antisymm (projected_edist_le X Y F g hgi hg z w)
  simpa only [hg, F.symm_apply_apply] using
    projected_edist_le Y X F.symm g.symm hginv hk (g z) (g w)

/-- The metric comparison retains the specified chart map as its isometry. -/
theorem isometry_of_projection_charts (X : Surface) (l : Lengths) (t : Triple)
    (f : X.carrier ≃ₜ Dumbbell l t) (hf : ProjectionChartIsometric X f) :
    @Isometry X.carrier (dumbbellSurface l t).carrier (intrinsicPseudoMetric X)
      (intrinsicPseudoMetric (dumbbellSurface l t)) (f.trans (dumbbellHomeomorph l t).symm) := by
  let A := dumbbellAtlas l t
  let E := dumbbellHomeomorph l t
  apply isometry_of_local_distance X (dumbbellSurface l t) (f.trans E.symm)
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

end Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsRealizeMetric
