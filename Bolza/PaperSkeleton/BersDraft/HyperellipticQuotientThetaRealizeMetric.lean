/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaProjectionCharts
public import Bolza.ThetaFamily.OrbitSurface.DoubleIntrinsic
import all Bolza.PaperSkeleton.BersDraft.HyperellipticCuffsRealizeMetric
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.ThetaFamily.AtlasMetric.ChainMetric
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaRealizeMetric

open scoped UpperHalfPlane ENNReal
open Set Filter Metric _root_.Topology Model
open Theta (Lengths Triple)
open ClosedGeodesicsLoops (projection_local_distance projection_continuous)
open MetricPants.LiftedSides (projection_open)
open HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainMetric (chainDist_eq_chart_dist)
open ThetaFamily.OrbitSurface.ConcreteAtlas ThetaFamily.OrbitSurface.ClosedDouble
open ThetaFamily.OrbitSurface.DoubleIntrinsic
open HyperellipticQuotientThetaProjectionCharts
open HyperellipticCuffsRealizeMetric (isometry_of_local_distance)

/-- The marked map from the actual surface to the canonical orbit carrier
preserves the intrinsic metric, using the projection germs on the exact
sewn surface. -/
theorem theta_isometry_of_pieces (X : Surface) (l : Lengths) (t : Triple)
    (E : Double (thetaHexagon l) t ≃ₜ X.carrier)
    (M : Bool → Bool → (ℍ ≃ᵢ ℍ))
    (hM : ∀ b c (q : Piece (thetaHexagon l)),
      E (incl (thetaHexagon l) t b (pieceInclusion (thetaHexagon l) c q)) =
        X.projection (M b c q.val)) :
    @Isometry X.carrier (closedDoubleSurface l t).carrier (intrinsicPseudoMetric X)
      (intrinsicPseudoMetric (closedDoubleSurface l t))
      (E.symm.trans (closedDoubleHomeomorph l t).symm) := by
  let A := pieceAtlas (thetaHexagon l) t
  let F := closedDoubleHomeomorph l t
  apply isometry_of_local_distance X (closedDoubleSurface l t) (E.symm.trans F.symm)
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective X x
  obtain ⟨j, m, h⟩ := theta_chart_germ X E M hM z
  have h' : ∀ᶠ w in 𝓝 z, E.symm (X.projection w) ∈ A.dom j ∧
      A.chart j (E.symm (X.projection w)) = m w := h
  have hz := h'.self_of_nhds
  obtain ⟨R, hR, hball⟩ := exists_chartClosedBall A j hz.1
  let V := chartPreimage A j (ball (A.chart j (E.symm (X.projection z))) (R / 4))
  have hzV : E.symm (X.projection z) ∈ V := ⟨hz.1, mem_ball_self (by positivity)⟩
  have hnear : ∀ᶠ w in 𝓝 z, E.symm (X.projection w) ∈ V :=
    (((isOpen_chartPreimage A j isOpen_ball).preimage
      (E.symm.continuous.comp (projection_continuous X))).mem_nhds hzV)
  obtain ⟨r, hr, hd⟩ := projection_local_distance X z
  obtain ⟨U, hU, hUo, hzU⟩ :=
    _root_.mem_nhds_iff.mp (h'.and (hnear.and (ball_mem_nhds z hr)))
  have hImg := (projection_open X _ hUo).mem_nhds (mem_image_of_mem X.projection hzU)
  filter_upwards [hImg] with y hy
  obtain ⟨w, hw, rfl⟩ := hy
  have hw' := hU hw
  change @edist _ (intrinsicPseudoMetric (closedDoubleSurface l t)).toEDist
      (F.symm (E.symm (X.projection z))) (F.symm (E.symm (X.projection w))) = _
  rw [closedDouble_intrinsic_eq, F.apply_symm_apply, F.apply_symm_apply,
    chainDist_eq_chart_dist A j _ hR hball hzV hw'.2.1, hz.2, hw'.1.2, m.dist_eq,
    hd z (mem_ball_self hr) w hw'.2.2, edist_dist]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaRealizeMetric
