/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedPieces
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionArea
import Bolza.ThinPartQuotientNullity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceArea

open Set MeasureTheory Topology Model Theta
open HyperbolicPolygons.Hexagon
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing
open HyperbolicPants.Area (pieceArea)
open HyperbolicPants.Topology (region_compact)
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.ActualSideGluingMotion (exists_signed_motion)
open MetricPants.CutSideHomeomorph (forgetCut forgetCut_continuous)
open MetricPants.LiftedSides (piece projection_open)
open ThetaFamily.DoubleAtlasBall (pieceInclusion pieceInclusion_isometry)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open ThetaFamily.OrbitSurface.NativeTransport (quotient_volume)
open ThetaFamily.OrbitSurface.ReflectionVolume (pieceMotion_measurePreserving)
open AC0070ThetaDistortionCutCongruence (placement)
open AC0070ThetaDistortionPlacedPieces
open AC0070ThetaDistortionProjectionArea (projection_measurePreserving_on_open)
open PaperSkeleton.ClosedGeodesicsLoops (projection_continuous)
open scoped UpperHalfPlane

local notation "K" => thetaHexagon BolzaFN.lengths

/-- Every ambient motion of a developed hexagon preserves the native area. -/
theorem motion_area (M : ℍ ≃ᵢ ℍ) :
    MeasurePreserving M (volume : Measure ℍ) volume := by
  obtain ⟨a, b, rfl⟩ := exists_signed_motion M
  exact pieceMotion_measurePreserving b a

/-- Native projection sends compact hyperbolic area-null sets to surface area-null sets. -/
theorem projection_compact_area_null (X : Surface) {C : Set ℍ} (hC : IsCompact C)
    (hNull : (volume : Measure ℍ) C = 0) :
    (PaperSkeleton.Model.volume X) (X.projection '' C) = 0 := by
  have hAmbient := ThinPartQuotientNullity.projection_compact_null X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) C hC hNull
  rw [← (quotient_volume X).map_eq, X.quotient.measurableEmbedding.map_apply]
  have hProj : X.quotient ∘ ThinPartEmbeddedCollar.ambientProjection X.group = X.projection :=
    funext X.projection_eq
  rw [← hProj, image_comp, preimage_image_eq _ X.quotient.injective]
  exact hAmbient

private theorem pieceArea_val :
    Measure.map (Subtype.val : Piece K → ℍ) (pieceArea K) =
      (volume : Measure ℍ).restrict (openHexagon K) := by
  have hVal := MeasurableEmbedding.subtypeVal (region_compact K).isClosed.measurableSet
  rw [pieceArea, hVal.map_comap, Subtype.range_val]
  apply Measure.restrict_congr_set
  change ∀ᵐ x ∂(volume : Measure ℍ), x ∈ region K ↔ x ∈ openHexagon K
  rw [ae_iff]
  have he : {x | ¬ (x ∈ region K ↔ x ∈ openHexagon K)} = region K \ openHexagon K := by
    ext x
    constructor
    · intro h
      exact ⟨by by_contra hx; exact h ⟨fun hx' => False.elim (hx hx'),
          fun ho => openHexagon_subset K ho⟩,
        fun hx => h ⟨fun _ => hx, fun ho => openHexagon_subset K ho⟩⟩
    · exact fun h he => h.2 (he.mp h.1)
  change (volume : Measure ℍ) {x | ¬ (x ∈ region K ↔ x ∈ openHexagon K)} = 0
  rw [he]
  exact openHexagon_diff_null K

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

/-- The fixed-side projection of one of the two model hexagons has the
literal area of the native developed open hexagon. -/
theorem placed_piece_area (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (c : Bool) :
    Measure.map (forgetCut X.val (piece X.val (D.side b) cut.z) ∘ placement P m hm ∘ pieceInclusion K c)
      (pieceArea K) =
      (PaperSkeleton.Model.volume X).restrict
        (X.val.projection '' (development P m c '' openHexagon K)) := by
  let M := development P m c
  have hM := motion_area M
  have hNative := projection_measurePreserving_on_open X.val
    (M.toHomeomorph.isOpenMap _ (openHexagon_isOpen K)) (developed_projection_injOn P m hm c)
  have hMotion := hM.restrict_image_emb M.toHomeomorph.measurableEmbedding (openHexagon K)
  have hV : Measurable (Subtype.val : Piece K → ℍ) := continuous_subtypeVal.measurable
  rw [show forgetCut X.val (piece X.val (D.side b) cut.z) ∘ placement P m hm ∘ pieceInclusion K c =
      (X.val.projection ∘ M) ∘ (Subtype.val : Piece K → ℍ) from
      funext (projection_development P m hm c),
    ← Measure.map_map (hNative.measurable.comp hMotion.measurable) hV,
    pieceArea_val]
  exact (hNative.comp hMotion).map_eq

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceArea

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPieceArea.placed_piece_area
