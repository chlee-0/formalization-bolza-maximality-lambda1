/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas
import all Bolza.ThetaFamily.DoubleAtlasPieceCriterion
import Bolza.ThetaFamily.Symmetry.MotionGerm
import Bolza.HyperbolicPants.Topology
import Bolza.ThinPartNativeMinimum
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaProjectionCharts

open scoped UpperHalfPlane
open Set Filter Metric _root_.Topology
open Model
open ClosedGeodesicsLoops (projection_continuous projection_local_distance)
open Straightening.Simplicity (projection_eq_iff_deck)
open MetricPants.LiftedSides (projection_open)
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing
open HyperbolicPants.Topology (region_compact)
open ThetaFamily.Double ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceOrientation)
open ThetaFamily.DoubleAtlasPieceCriterion (double_piece_representative)
open ThetaFamily.Symmetry.MotionGerm (finite_isometry_germ)
open ThinPartUniformizingAction (nativeSL2)

private theorem projection_injOn_ball (X : Surface) (z : ℍ) :
    ∃ r > 0, InjOn X.projection (ball z r) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance X z
  refine ⟨r, hr, fun u hu v hv he => ?_⟩
  have h := hd u hu v hv
  rw [he, (intrinsicPseudoMetric X).edist_self] at h
  exact edist_eq_zero.mp h.symm

private theorem bounded_lifts (X : Surface) (H : RightAngledHexagon)
    (M : Bool → Bool → (ℍ ≃ᵢ ℍ)) (z : ℍ) (r : ℝ) :
    ∃ S : Set X.group, S.Finite ∧ ∀ w ∈ ball z r, ∀ (b c : Bool) (q : Piece H)
      (k : X.group), (k : ℍ ≃ᵢ ℍ) (M b c q.val) = w → k ∈ S := by
  let K : Set ℍ := ⋃ b : Bool, ⋃ c : Bool, M b c '' region H
  have hK : IsCompact K := isCompact_iUnion fun b => isCompact_iUnion fun c =>
    (region_compact H).image (M b c).continuous
  obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 z
  refine ⟨_, ThinPartNativeMinimum.finite_motions X.group X.disjoint K hK (R + r), ?_⟩
  intro w hw b c q k hk
  have hq : M b c q.val ∈ K := mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, q.val, q.property, rfl⟩⟩
  refine ⟨M b c q.val, hq, ?_⟩
  rw [hk]
  have hwz : dist z w ≤ r := by
    rw [dist_comm]
    exact (mem_ball.mp hw).le
  exact (dist_triangle _ z _).trans (add_le_add (mem_closedBall.mp (hKR hq)) hwz)

/-- The ambient motions on the four closed hexagons give an isometric
germ for the marked map in the sewn atlas. This also applies at seam and
cuff identifications. -/
theorem theta_chart_germ (X : Surface) {H : RightAngledHexagon} {t : Fin 3 → ℝ}
    (E : Double H t ≃ₜ X.carrier) (M : Bool → Bool → (ℍ ≃ᵢ ℍ))
    (hM : ∀ b c (q : Piece H),
      E (incl H t b (pieceInclusion H c q)) = X.projection (M b c q.val))
    (z : ℍ) :
    ∃ (C : PieceChart H t) (m : ℍ ≃ᵢ ℍ), ∀ᶠ w in 𝓝 z,
      E.symm (X.projection w) ∈ C.dom ∧ chartTotal C (E.symm (X.projection w)) = m w := by
  let g₀ : ℍ → Double H t := E.symm ∘ X.projection
  have hg₀ : Continuous g₀ := E.symm.continuous.comp (projection_continuous X)
  obtain ⟨C, hC⟩ := ThetaFamily.OrbitSurface.ConcreteAtlas.pieceCharts_cover H t (g₀ z)
  obtain ⟨r, hr, hi⟩ := projection_injOn_ball X z
  obtain ⟨S, hS, hfin⟩ := bounded_lifts X H M z r
  letI liftFinite : Finite S := hS.to_subtype
  let U : Set ℍ := ball z r ∩ g₀ ⁻¹' C.dom
  have hU : IsOpen U := isOpen_ball.inter (C.isOpen_dom.preimage hg₀)
  have hz : z ∈ U := ⟨mem_ball_self hr, hC⟩
  let j : U → C.dom := fun w => ⟨g₀ w.val, w.property.2⟩
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact (hg₀.comp continuous_subtypeVal).subtype_mk _
    · intro w v he
      exact Subtype.ext (hi w.property.1 v.property.1
        (E.symm.injective (congrArg Subtype.val he)))
    · intro V hV
      have he : j '' V = Subtype.val ⁻¹' (g₀ '' (Subtype.val '' V)) := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.val, ⟨w, hw, rfl⟩, rfl⟩
        · rintro ⟨w, ⟨v, hv, rfl⟩, he⟩
          exact ⟨v, hv, Subtype.ext he⟩
      rw [he]
      exact ((E.symm.isOpenMap.comp (projection_open X)) _
        (hU.isOpenMap_subtypeVal _ hV)).preimage continuous_subtypeVal
  let g : U → ℍ := C.coord ∘ j
  choose a ha using C.pieces
  let candidates : Bool × Bool × S → ℍ ≃ᵢ ℍ := fun p =>
    (nativeSL2 (a p.1 p.2.1) * pieceOrientation p.2.1) *
      ((M p.1 p.2.1).symm * (p.2.2.val : ℍ ≃ᵢ ℍ).symm)
  have hh (w : U) : ∃ p, g w = candidates p w.val := by
    obtain ⟨b, c, q, hq⟩ := double_piece_representative (g₀ w.val)
    have hp : X.projection (M b c q.val) = X.projection w.val :=
      (hM b c q).symm.trans ((congrArg E hq).trans (E.apply_symm_apply _))
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hp
    have hwdom : g₀ w.val ∈ C.dom := w.property.2
    have hmem : incl H t b (pieceInclusion H c q) ∈ C.dom := hq.symm ▸ hwdom
    refine ⟨(b, c, ⟨k, hfin w.val w.property.1 b c q k hk⟩), ?_⟩
    have hw : j w = ⟨incl H t b (pieceInclusion H c q), hmem⟩ := Subtype.ext hq.symm
    change C.coord (j w) = _
    rw [hw, ha b c q hmem]
    simp only [candidates, IsometryEquiv.mul_apply, ← hk, IsometryEquiv.symm_apply_apply]
  obtain ⟨p, hp⟩ := finite_isometry_germ hU.isOpenEmbedding_subtypeVal
    (C.isOpenEmbedding_coord.comp hj) candidates hh (⟨z, hz⟩ : U)
  refine ⟨C, candidates p, ?_⟩
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨z, hz⟩ : U)]
  change ∀ᶠ w : U in 𝓝 (⟨z, hz⟩ : U), g₀ w.val ∈ C.dom ∧
    chartTotal C (g₀ w.val) = candidates p w.val
  exact hp.mono (fun w hw => ⟨w.property.2, (chartTotal_on C w.property.2).trans hw⟩)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaProjectionCharts
