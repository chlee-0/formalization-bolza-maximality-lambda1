/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.PieceSlices
public import Bolza.ThetaFamily.Dumbbell.FullAtlas
import Bolza.ThetaFamily.OrbitSurface.DoublePieces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.PatchPartition

open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
open Set MeasureTheory
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing HyperbolicPants.Area
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleAtlasBall
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.PieceChart
open ThetaFamily.Dumbbell.FullAtlas ThetaFamily.Dumbbell.PieceMeasures ThetaFamily.Dumbbell.PieceSlices
open ThetaFamily.Developing.DevelopedCover ThetaFamily.OrbitSurface.DoublePieces
open ThinPartUniformizingAction (nativeSL2)

variable {l : Lengths} {t : Triple}
variable (D : DevelopedCover (Dumbbell l t) (dumbbellAtlas l t))
variable (m : BranchKey → (ℍ ≃ᵢ ℍ)) (U : Set ℍ) (S : Set (Dumbbell l t))

private theorem volume_image (e : ℍ ≃ᵢ ℍ) (T : Set ℍ) :
    (volume : Measure ℍ) (e '' T) = volume T := by
  have h : MeasurableEmbedding (e : ℍ → ℍ) := e.toHomeomorph.measurableEmbedding
  calc
    _ = (Measure.map e (volume : Measure ℍ)) (e '' T) :=
      congrArg (fun μ : Measure ℍ => μ (e '' T)) (isometry_measurePreserving e).map_eq.symm
    _ = _ := by rw [h.map_apply, preimage_image_eq _ e.injective]

private theorem slice_fits (k : BranchKey) (p : Piece (hexagon l k.1.1))
    (hp : p ∈ slice D m U S k)
    (hex : ∃ e : Bool, fits D m U (k.1, e) p) :
    fits D m U k p := by
  obtain ⟨i, e⟩ := k
  cases e
  · exact hp.2
  · obtain ⟨f, hf⟩ := hex
    cases f
    · exact (hp.2 hf).elim
    · exact hf

private theorem slice_select (i : Bool × Bool) (p : Piece (hexagon l i.1))
    (hp : pieceMap l t i p ∈ S) :
    ∃ e : Bool, p ∈ slice D m U S (i, e) := by
  by_cases h : fits D m U (i, false) p
  · exact ⟨false, hp, h⟩
  · exact ⟨true, hp, h⟩

private theorem slice_unique {i : Bool × Bool} {e f : Bool} {p : Piece (hexagon l i.1)}
    (he : p ∈ slice D m U S (i, e)) (hf : p ∈ slice D m U S (i, f)) :
    e = f := by
  cases e <;> cases f
  · rfl
  · exact (hf.2 he.2).elim
  · exact (he.2 hf.2).elim
  · rfl

private theorem slice_null_overlap
    (hfit : ∀ (k : BranchKey) (p : Piece (hexagon l k.1.1)),
      p ∈ slice D m U S k → fits D m U k p) :
    Pairwise (fun k j => AEDisjoint (volume : Measure ℍ)
      (m k '' (Subtype.val '' slice D m U S k))
      (m j '' (Subtype.val '' slice D m U S j))) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ hne
  change (volume : Measure ℍ) (_ ∩ _) = 0
  apply measure_mono_null (t := m (i, e) '' ⋃ b, (hexagon l i.1).side b)
  · rintro w ⟨⟨_, ⟨p, hp, rfl⟩, he⟩, ⟨_, ⟨q, hq, rfl⟩, hf⟩⟩
    have hp' := (hfit (i, e) p hp).2
    have hq' := (hfit (j, f) q hq).2
    have heq : pieceMap l t i p = pieceMap l t j q :=
      hp'.symm.trans ((congrArg D.pr (he.trans hf.symm)).trans hq')
    rcases pieceMap_fibre heq with hs | ⟨hij, hv⟩
    · exact ⟨p.val, hs, he⟩
    · subst j
      have hpq : p = q := Subtype.ext hv
      subst q
      exact (hne (congrArg (Prod.mk i) (slice_unique D m U S hp hq))).elim
  · rw [volume_image, piece_side_null]

variable {D U S}

/-- The four hexagon measures add to the native measure on a developed
patch, even when one hexagon uses both collar formulas. -/
theorem native_piece_partition
    (C : PieceChart l t (fun b c => sewingFrame l b * pieceOrientation c))
    (a : SL(2, ℝ)) (hU : MeasurableSet U) (hS : MeasurableSet S)
    (hchart : ∀ w ∈ U, D.pr w ∈ C.dom ∧ chartTotal C (D.pr w) = nativeSL2 a w)
    (hsub : S ⊆ D.pr '' U) :
    (volume : Measure ℍ) (D.pr ⁻¹' S ∩ U) = sewnVolume l t S := by
  classical
  choose b hb using C.pieces
  let m : BranchKey → (ℍ ≃ᵢ ℍ) := fun k =>
    nativeSL2 (a⁻¹ * b k.1.1 k.1.2 k.2) * (sewingFrame l k.1.1 * pieceOrientation k.1.2)
  let V : BranchKey → Set ℍ := fun k => m k '' (Subtype.val '' slice D m U S k)
  have hinj : InjOn D.pr U := by
    intro x hx y hy he
    exact (nativeSL2 a).injective ((hchart x hx).2.symm.trans
      ((congrArg (chartTotal C) he).trans (hchart y hy).2))
  have hex (i : Bool × Bool) (p : Piece (hexagon l i.1)) (hp : pieceMap l t i p ∈ S) :
      ∃ k : Bool, fits D m U (i, k) p := by
    obtain ⟨w, hw, he⟩ := hsub hp
    obtain ⟨hc, hv⟩ := hchart w hw
    rw [he] at hc hv
    obtain ⟨k, hk⟩ := hb i.1 i.2 p hc
    have h := ((chartTotal_on C hc).trans hk).symm.trans hv
    have hm : m (i, k) p.val = w := by
      change (nativeSL2 (a⁻¹ * b i.1 i.2 k) * (sewingFrame l i.1 * pieceOrientation i.2)) p.val = w
      rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h, nativeSL2.map_inv]
      exact (nativeSL2 a).symm_apply_apply w
    refine ⟨k, ?_⟩
    change m (i, k) p.val ∈ U ∧ D.pr (m (i, k) p.val) = pieceMap l t i p
    rw [hm]
    exact ⟨hw, he⟩
  have hfit (k : BranchKey) (p : Piece (hexagon l k.1.1)) (hp : p ∈ slice D m U S k) :
      fits D m U k p := slice_fits D m U S k p hp (hex k.1 p hp.1)
  have hcover : (⋃ k, V k) = D.pr ⁻¹' S ∩ U := by
    ext w
    constructor
    · intro hw
      obtain ⟨k, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.mp hw
      have hh := hfit k p hp
      refine ⟨?_, hh.1⟩
      change D.pr (m k p.val) ∈ S
      rw [hh.2]
      exact hp.1
    · rintro ⟨hw, hu⟩
      obtain ⟨outer, inner, p, hp⟩ := piece_representative (D.pr w)
      have heq : pieceMap l t (outer, inner) p = D.pr w := hp
      have hp' : pieceMap l t (outer, inner) p ∈ S := by
        rw [heq]
        exact hw
      obtain ⟨e, he⟩ := slice_select D m U S (outer, inner) p hp'
      have hh := hfit ((outer, inner), e) p he
      exact mem_iUnion.mpr ⟨((outer, inner), e), p.val, ⟨p, he, rfl⟩,
        hinj hh.1 hu (hh.2.trans heq)⟩
  have hmeas (k : BranchKey) : MeasurableSet (V k) := by
    have hv : MeasurableEmbedding (Subtype.val : Piece (hexagon l k.1.1) → ℍ) :=
      MeasurableEmbedding.subtype_coe
        (HyperbolicPants.Topology.region_compact (hexagon l k.1.1)).isClosed.measurableSet
    have hm : MeasurableEmbedding (m k : ℍ → ℍ) := (m k).toHomeomorph.measurableEmbedding
    exact hm.measurableSet_image.mpr (hv.measurableSet_image.mpr
      (slice_measurable D m U S hU hS k))
  rw [← hcover, measure_iUnion₀ (slice_null_overlap D m U S hfit)
    (fun k => (hmeas k).nullMeasurableSet), tsum_fintype, sewnVolume_apply hS, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hvol (e : Bool) : volume (V (i, e)) =
      pieceArea (hexagon l i.1) (slice D m U S (i, e)) := by
    rw [pieceArea_eq_volume _ (slice_measurable D m U S hU hS (i, e))]
    exact volume_image _ _
  have hu : (Finset.univ : Finset Bool) = {false, true} := by ext e; cases e <;> simp
  simp only [hu, Finset.sum_insert (by simp : false ∉ ({true} : Finset Bool)), Finset.sum_singleton]
  change volume (V (i, false)) + volume (V (i, true)) =
    pieceArea (hexagon l i.1) (pieceMap l t i ⁻¹' S)
  rw [hvol false, hvol true]
  exact slice_volume_add D m U S hU hS i

end Bolza.ThetaFamily.Dumbbell.PatchPartition
