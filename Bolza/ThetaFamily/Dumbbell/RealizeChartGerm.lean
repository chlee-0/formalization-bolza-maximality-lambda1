/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCharts
import Bolza.ThetaFamily.Symmetry.MotionGerm
import Bolza.HyperbolicPants.Topology
import Bolza.ThinPartNativeMinimum
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeChartGerm

open scoped UpperHalfPlane
open Set Filter Metric _root_.Topology
open PaperSkeleton.Model
open PaperSkeleton.Theta (Lengths Triple)
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous projection_local_distance)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open HyperbolicPants.Topology (region_compact)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceOrientation)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.Dumbbell.RealizeCharts
open ThetaFamily.Symmetry.MotionGerm (finite_isometry_germ)
open ThinPartUniformizingAction (nativeSL2)

private theorem projection_injOn_ball (X : Surface) (z : ℍ) :
    ∃ r > 0, InjOn X.projection (ball z r) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance X z
  refine ⟨r, hr, fun u hu v hv he => ?_⟩
  have h := hd u hu v hv
  rw [he, (intrinsicPseudoMetric X).edist_self] at h
  exact edist_eq_zero.mp h.symm

private theorem bounded_lifts (X : Surface) {l : Lengths}
    (M : Bool → Bool → (ℍ ≃ᵢ ℍ)) (z : ℍ) (r : ℝ) :
    ∃ S : Set X.group, S.Finite ∧ ∀ w ∈ ball z r, ∀ (b c : Bool) (q : Piece (hexagon l b))
      (k : X.group), (k : ℍ ≃ᵢ ℍ) (M b c q.val) = w → k ∈ S := by
  let K : Set ℍ := ⋃ b : Bool, ⋃ c : Bool, M b c '' region (hexagon l b)
  have hK : IsCompact K := isCompact_iUnion fun b => isCompact_iUnion fun c =>
    (region_compact (hexagon l b)).image (M b c).continuous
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

/-- The DB1 chart formulas and the four lifted piece formulas agree as a germ.
Each chart candidate retains its branch bit, including at self-glued cuffs. -/
theorem projectionChartIsometric_of_pieces (X : Surface) {l : Lengths} {t : Triple}
    (E : Dumbbell l t ≃ₜ X.carrier) (M : Bool → Bool → (ℍ ≃ᵢ ℍ))
    (hM : ∀ b c (q : Piece (hexagon l b)),
      E (incl l t b (pieceInclusion (hexagon l b) c q)) = X.projection (M b c q.val)) :
    ProjectionChartIsometric X E.symm := by
  intro z
  let A := dumbbellAtlas l t
  let g₀ : ℍ → Dumbbell l t := E.symm ∘ X.projection
  have hg₀ : Continuous g₀ := E.symm.continuous.comp (projection_continuous X)
  obtain ⟨C, hC⟩ := A.cover (g₀ z)
  obtain ⟨r, hr, hi⟩ := projection_injOn_ball X z
  obtain ⟨S, hS, hfin⟩ := bounded_lifts (l := l) X M z r
  letI liftFinite : Finite S := hS.to_subtype
  let U : Set ℍ := ball z r ∩ g₀ ⁻¹' C.dom
  have hU : IsOpen U := isOpen_ball.inter (C.isOpen_dom.preimage hg₀)
  have hz : z ∈ U := ⟨mem_ball_self hr, hC⟩
  let f : U → ℍ := Subtype.val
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
  let candidates : Bool × Bool × Bool × S → ℍ ≃ᵢ ℍ := fun p =>
    (nativeSL2 (a p.1 p.2.1 p.2.2.1) * (sewingFrame l p.1 * pieceOrientation p.2.1)) *
      ((M p.1 p.2.1).symm * (p.2.2.2.val : ℍ ≃ᵢ ℍ).symm)
  have hh (w : U) : ∃ p, g w = candidates p (f w) := by
    obtain ⟨b, c, q, hq⟩ := piece_representative (g₀ w.val)
    have hp : X.projection (M b c q.val) = X.projection w.val :=
      (hM b c q).symm.trans ((congrArg E hq).trans (E.apply_symm_apply _))
    obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hp
    have hwdom : g₀ w.val ∈ C.dom := w.property.2
    have hmem : incl l t b (pieceInclusion (hexagon l b) c q) ∈ C.dom := hq.symm ▸ hwdom
    obtain ⟨d, hd⟩ := ha b c q hmem
    refine ⟨(b, c, d, ⟨k, hfin w.val w.property.1 b c q k hk⟩), ?_⟩
    have hw : j w = ⟨incl l t b (pieceInclusion (hexagon l b) c q), hmem⟩ := Subtype.ext hq.symm
    change C.coord (j w) = _
    rw [hw, hd]
    simp only [candidates, f, IsometryEquiv.mul_apply, ← hk,
      IsometryEquiv.symm_apply_apply]
  obtain ⟨p, hp⟩ := finite_isometry_germ hU.isOpenEmbedding_subtypeVal
    (C.isOpenEmbedding_coord.comp hj) candidates hh (⟨z, hz⟩ : U)
  refine ⟨C, candidates p, ?_⟩
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨z, hz⟩ : U)]
  change ∀ᶠ w : U in 𝓝 (⟨z, hz⟩ : U), g₀ w.val ∈ C.dom ∧
    chartTotal C (g₀ w.val) = candidates p w.val
  exact hp.mono (fun w hw => ⟨w.property.2, (chartTotal_on C w.property.2).trans hw⟩)

end Bolza.ThetaFamily.Dumbbell.RealizeChartGerm
