/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.OrbitSurface.DoublePieces
public import Bolza.ThetaFamily.OrbitSurface.ReflectionVolume
public import Bolza.ThetaFamily.OrbitSurface.ConcreteAtlas

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.PieceVolume

open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
open Set Topology MeasureTheory
open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.Area
open ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasBall ThetaFamily.DoubleAtlasPieceChart
open ThetaFamily.OrbitSurface.ConcreteAtlas
open ThetaFamily.OrbitSurface.DoublePieces
open ThetaFamily.OrbitSurface.ReflectionVolume
open ThetaFamily.OrbitSurface.DoubleVolumeData
open ThetaFamily.Developing.DevelopedCover
open ThinPartUniformizingAction (nativeSL2)

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

theorem sewnVolume_apply (S : Set (Double H t)) (hS : MeasurableSet S) :
    sewnVolume H t S = ∑ b : Bool × Bool, pieceArea H (pieceMap H t b ⁻¹' S) := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [sewnVolume, Measure.add_apply,
    Measure.map_apply (incl_continuous H t false).measurable hS,
    Measure.map_apply (incl_continuous H t true).measurable hS, Fintype.sum_prod_type]
  simp [hu, hS, pantsArea, Measure.add_apply, Measure.map_apply,
    (left_isometry H).continuous.measurable, (right_isometry H).continuous.measurable,
    (incl_continuous H t false).measurable hS, (incl_continuous H t true).measurable hS,
    pieceMap, pieceInclusion, preimage_comp]

/-- On a developed patch in a piece chart, the preimage of a measurable
set is assembled from its four native hexagon regions. Their intersections
are null because the source representatives lie on sides. -/
theorem native_piece_partition (D : DevelopedCover (Double H t) (pieceAtlas H t))
    (c : PieceChart H t) (a : SL(2, ℝ)) (U : Set ℍ)
    (hchart : ∀ w ∈ U, D.pr w ∈ c.dom ∧ chartTotal c (D.pr w) = nativeSL2 a w)
    (S : Set (Double H t)) (hS : MeasurableSet S) (hsub : S ⊆ D.pr '' U) :
    (volume : Measure ℍ) (D.pr ⁻¹' S ∩ U) = sewnVolume H t S := by
  classical
  choose b hb using c.pieces
  let m : Bool × Bool → (ℍ ≃ᵢ ℍ) := fun i =>
    nativeSL2 (a⁻¹ * b i.1 i.2) * pieceOrientation i.2
  let P : Bool × Bool → Set (Piece H) := fun i => pieceMap H t i ⁻¹' S
  let V : Bool × Bool → Set ℍ := fun i => m i '' (Subtype.val '' P i)
  have hP (i : Bool × Bool) : MeasurableSet (P i) :=
    (continuous_pieceMap H t i).measurable hS
  have hM (i : Bool × Bool) : MeasurableEmbedding (m i) :=
    (m i).toHomeomorph.measurableEmbedding
  have hvol (i : Bool × Bool) (T : Set ℍ) :
      (volume : Measure ℍ) (m i '' T) = volume T := by
    have hm : MeasurePreserving (m i : ℍ → ℍ) (volume : Measure ℍ) volume :=
      pieceMotion_measurePreserving i.2 (a⁻¹ * b i.1 i.2)
    calc
      _ = (Measure.map (m i) (volume : Measure ℍ)) (m i '' T) :=
        congrArg (fun μ : Measure ℍ => μ (m i '' T)) hm.map_eq.symm
      _ = _ := by rw [(hM i).map_apply, preimage_image_eq _ (m i).injective]
  have hformula (i : Bool × Bool) (p : Piece H) (w : ℍ) (hw : w ∈ U)
      (he : D.pr w = pieceMap H t i p) : m i p.val = w := by
    obtain ⟨hd, hco⟩ := hchart w hw
    rw [he] at hd hco
    have hp := hb i.1 i.2 p hd
    have he' := ((chartTotal_on c hd).trans hp).symm.trans hco
    change (nativeSL2 (a⁻¹ * b i.1 i.2) * pieceOrientation i.2) p.val = w
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, he',
      nativeSL2.map_inv]
    exact (nativeSL2 a).symm_apply_apply w
  have hrep (i : Bool × Bool) (p : Piece H) (hp : p ∈ P i) :
      m i p.val ∈ U ∧ D.pr (m i p.val) = pieceMap H t i p := by
    obtain ⟨w, hw, he⟩ := hsub hp
    rw [hformula i p w hw he]
    exact ⟨hw, he⟩
  have hcover : (⋃ i, V i) = D.pr ⁻¹' S ∩ U := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.mp hw
      have hh := hrep i p hp
      refine ⟨?_, hh.1⟩
      change D.pr (m i p.val) ∈ S
      rw [hh.2]
      exact hp
    · rintro ⟨hs, hw⟩
      obtain ⟨i, p, hp⟩ := pieceMaps_cover H t (D.pr w)
      have hPp : p ∈ P i := by
        change pieceMap H t i p ∈ S
        rwa [hp]
      exact mem_iUnion.mpr ⟨i, p.val, ⟨p, hPp, rfl⟩, hformula i p w hw hp.symm⟩
  have hnull : Pairwise (fun i j => AEDisjoint (volume : Measure ℍ) (V i) (V j)) := by
    intro i j hij
    change (volume : Measure ℍ) (V i ∩ V j) = 0
    apply measure_mono_null (t := m i '' ⋃ k, H.side k)
    · rintro w ⟨⟨_, ⟨p, hp, rfl⟩, hep⟩, ⟨_, ⟨q, hq, rfl⟩, heq⟩⟩
      refine ⟨p.val, pieceMap_overlap H t hij (p := p) (q := q) ?_, hep⟩
      exact (hrep i p hp).2.symm.trans
        ((congrArg D.pr (hep.trans heq.symm)).trans (hrep j q hq).2)
    · rw [hvol, piece_side_null]
  have hmeas (i : Bool × Bool) : MeasurableSet (V i) :=
    (hM i).measurableSet_image.mpr
      ((MeasurableEmbedding.subtype_coe
        (HyperbolicPants.Topology.region_compact H).isClosed.measurableSet).measurableSet_image.mpr (hP i))
  rw [← hcover, measure_iUnion₀ hnull (fun i => (hmeas i).nullMeasurableSet), tsum_fintype,
    sewnVolume_apply S hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pieceArea_eq_volume H (hP i)]
  exact hvol i _

end Bolza.ThetaFamily.OrbitSurface.PieceVolume
