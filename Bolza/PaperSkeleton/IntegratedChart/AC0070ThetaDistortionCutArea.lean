/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceArea

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutArea

open Set MeasureTheory Topology Model Theta
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPolygons.Coordinates (form coord)
open HyperbolicPants.Gluing
open HyperbolicPants.Area (pantsArea pieceArea)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.CutArcLift (cutInterior)
open MetricPants.CutSideHomeomorph (forgetCut forgetCut_continuous sideView sideView_surjective)
open MetricPants.LiftedSides (piece projection_open)
open ThetaFamily.DoubleAtlasBall (pieceInclusion)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.DoublePieces (piece_side_null)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionPlacedPieces
open AC0070ThetaDistortionPieceArea
open scoped UpperHalfPlane

local notation "K" => thetaHexagon BolzaFN.lengths

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The fixed Bolza placement with its cut labels forgotten. -/
def projectPant (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) : Pants K → X.val.carrier :=
  forgetCut X.val (piece X.val (D.side b) cut.z) ∘ placement P m hm

private def face (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (c : Bool) : Set X.val.carrier :=
  X.val.projection '' (development P m c '' openHexagon K)

private theorem face_open (P : CutPants cut) (m : ℍ ≃ᵢ ℍ) (c : Bool) :
    IsOpen (face P m c) :=
  projection_open X.val _ ((development P m c).toHomeomorph.isOpenMap _ (openHexagon_isOpen K))

private theorem face_subset_side (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) :
    face P m c ⊆ D.side b := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  let p : Piece K := ⟨q, openHexagon_subset K hq⟩
  let x : cutInterior X.val (piece X.val (D.side b) cut.z) :=
    ⟨_, placed_inside_cut P m hm c (q := p) (fun i => mem_iInter.mp hq (cuffIndex i))⟩
  have hx := (sideView X.val x).property
  change forgetCut X.val _ (placement P m hm (pieceInclusion K c p)) ∈ D.side b at hx
  rwa [projection_development] at hx

private theorem faces_disjoint (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    Disjoint (face P m false) (face P m true) := by
  apply disjoint_left.mpr
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨r, hr, rfl⟩, he⟩
  let v : Piece K := ⟨q, openHexagon_subset K hq⟩
  let w : Piece K := ⟨r, openHexagon_subset K hr⟩
  have e := developed_projection_eq P m hm
    (q := v) (r := w) (c := false) (d := true)
    (fun i => mem_iInter.mp hq (cuffIndex i)) (fun i => mem_iInter.mp hr (cuffIndex i)) he.symm
  have hs := ((left_eq_right_iff K v w).mp e).2
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show q ∈ seams K from hs)
  exact (mem_iInter.mp hq (seamIndex i)).ne ((K).side_subset_line _ hi)

private theorem omitted_faces_null (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    (PaperSkeleton.Model.volume X.val) (D.side b \ (face P m false ∪ face P m true)) = 0 := by
  let edges : Set ℍ := ⋃ i, (K).side i
  let F (c : Bool) := X.val.projection '' (development P m c '' edges)
  have hc : IsCompact edges := isCompact_iUnion fun i => ThinPartFanMeasure.spoke_compact _ _
  have hn (c : Bool) : (PaperSkeleton.Model.volume X.val) (F c) = 0 := by
    let M := development P m c
    have hvol := motion_area M
    have hImage : (volume : Measure ℍ) (M '' edges) = (volume : Measure ℍ) edges := by
      have hImage := hvol.measure_preimage_emb M.toHomeomorph.measurableEmbedding (M '' edges)
      change (volume : Measure ℍ) (M ⁻¹' (M '' edges)) =
        (volume : Measure ℍ) (M '' edges) at hImage
      rw [preimage_image_eq _ M.injective] at hImage
      exact hImage.symm
    exact projection_compact_area_null X.val (hc.image M.continuous)
      (hImage.trans (piece_side_null (H := K)))
  apply measure_mono_null (t := F false ∪ F true) _ (measure_union_null (hn false) (hn true))
  rintro y ⟨hy, hmiss⟩
  obtain ⟨x, hx⟩ := sideView_surjective X.val cut.hz (D.openSide b) (D.connectedSide b) ⟨y, hy⟩
  let w := (placement P m hm).symm x.val
  have hRep : ∃ c q, pieceInclusion K c q = w := by
    have hw : w ∈ range (left K) ∪ range (right K) := by
      rw [range_left_union_right]
      exact mem_univ _
    rcases hw with ⟨q, he⟩ | ⟨q, he⟩
    · exact ⟨false, q, he⟩
    · exact ⟨true, q, he⟩
  obtain ⟨c, q, hq⟩ := hRep
  have he : X.val.projection (development P m c q.val) = y := by
    rw [← projection_development P m hm c q, hq,
      show placement P m hm w = x.val from (placement P m hm).apply_symm_apply _]
    exact congrArg Subtype.val hx
  have hNot : q.val ∉ openHexagon K := fun hq' => hmiss (by
    have hh : y ∈ face P m c := ⟨_, ⟨q.val, hq', rfl⟩, he⟩
    cases c
    · exact Or.inl hh
    · exact Or.inr hh)
  have hEdge : q.val ∈ edges := by
    by_contra hz
    apply hNot
    refine mem_iInter.mpr fun i => ?_
    change form (coord q.val) ((K).line i).outward < 0
    have hscore : form (coord q.val) ((K).line i).outward ≤ 0 := mem_iInter.mp q.property i
    refine lt_of_le_of_ne hscore ?_
    intro hzero
    exact hz (mem_iUnion.mpr ⟨i, (HyperbolicPants.HexagonFaces.mem_side_iff K i q.val).mpr
      ⟨q.property, hzero⟩⟩)
  have hf : y ∈ F c := ⟨_, ⟨q.val, hEdge, rfl⟩, he⟩
  cases c
  · exact Or.inl hf
  · exact Or.inr hf

/-- Transport the full model pants area to the native open Bolza side.
The omitted seams and cuff traces have zero native area. -/
theorem projectPant_measurePreserving (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) :
    MeasurePreserving (projectPant P m hm) (pantsArea K)
      ((PaperSkeleton.Model.volume X.val).restrict (D.side b)) := by
  let μ := PaperSkeleton.Model.volume X.val
  have hMeas : Measurable (projectPant P m hm) :=
    ((forgetCut_continuous X.val _).comp (placement P m hm).continuous).measurable
  refine ⟨hMeas, ?_⟩
  rw [pantsArea, Measure.map_add _ _ hMeas,
    Measure.map_map hMeas (left_isometry K).continuous.measurable,
    Measure.map_map hMeas (right_isometry K).continuous.measurable]
  let F := forgetCut X.val (piece X.val (D.side b) cut.z)
  change Measure.map (F ∘ placement P m hm ∘ pieceInclusion K false) (pieceArea K) +
    Measure.map (F ∘ placement P m hm ∘ pieceInclusion K true) (pieceArea K) = _
  dsimp only [F]
  rw [placed_piece_area P m hm false, placed_piece_area P m hm true]
  change μ.restrict (face P m false) + μ.restrict (face P m true) = _
  rw [← Measure.restrict_union (faces_disjoint P m hm) (face_open P m true).measurableSet]
  apply Measure.restrict_congr_set
  change ∀ᵐ x ∂μ, x ∈ face P m false ∪ face P m true ↔ x ∈ D.side b
  rw [ae_iff]
  have hsub := union_subset (face_subset_side P m hm false) (face_subset_side P m hm true)
  have he : {x | ¬ (x ∈ face P m false ∪ face P m true ↔ x ∈ D.side b)} =
      D.side b \ (face P m false ∪ face P m true) := by
    ext x
    exact ⟨fun h => ⟨by by_contra hx; exact h ⟨fun hy => hsub hy,
      fun hy => False.elim (hx hy)⟩, fun hx => h ⟨fun hy => hsub hy, fun _ => hx⟩⟩,
      fun h he => h.2 (he.mpr h.1)⟩
  rw [he]
  exact omitted_faces_null P m hm

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutArea

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutArea.projectPant_measurePreserving
