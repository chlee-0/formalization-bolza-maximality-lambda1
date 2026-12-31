/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthOriented
import Bolza.HyperbolicPants.Area

/-! Transport of the actual closed hexagon area under its marked placement. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedArea

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPolygons.Area (region)
open HyperbolicPants.Gluing (Piece)
open HyperbolicPants.Area (pieceArea)
open HyperbolicPants.Topology (region_compact)
open ThinPartUniformizingAction (nativeSL2)
open LengthMap (pieceMotion motion_measurePreserving)

/-- The area on the hexagon subtype is the native measure restricted to
the closed hexagon after inclusion. -/
theorem subtype_measurePreserving (H : RightAngledHexagon) :
    MeasurePreserving (Subtype.val : Piece H → ℍ) (pieceArea H) (volume.restrict (region H)) := by
  have he := MeasurableEmbedding.subtypeVal (region_compact H).isClosed.measurableSet
  refine ⟨he.measurable, ?_⟩
  rw [pieceArea, he.map_comap, Subtype.range_val]

/-- The marked isometry transports the area on the hexagon itself. -/
theorem pieceMotion_measurePreserving {H K : RightAngledHexagon} (a : SL(2, ℝ))
    (ha : ∀ p, nativeSL2 a p ∈ region K ↔ p ∈ region H) :
    MeasurePreserving (pieceMotion a ha) (pieceArea H) (pieceArea K) := by
  have hm := motion_measurePreserving a
  have he := (pieceMotion a ha).continuous.measurable
  have hK := (region_compact K).isClosed.measurableSet
  have hr := hm.restrict_preimage hK
  rw [show nativeSL2 a ⁻¹' region K = region H from Set.ext ha] at hr
  have hHval := subtype_measurePreserving H
  have hKval := subtype_measurePreserving K
  refine ⟨he, ?_⟩
  apply (MeasurableEmbedding.subtypeVal hK).map_injective
  rw [Measure.map_map hKval.measurable he]
  change (pieceArea H).map (nativeSL2 a ∘ (Subtype.val : Piece H → ℍ)) =
    (pieceArea K).map Subtype.val
  rw [← Measure.map_map hm.measurable hHval.measurable, hHval.map_eq,
    hr.map_eq, hKval.map_eq]

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedArea

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedArea.subtype_measurePreserving
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.PlacedArea.pieceMotion_measurePreserving
