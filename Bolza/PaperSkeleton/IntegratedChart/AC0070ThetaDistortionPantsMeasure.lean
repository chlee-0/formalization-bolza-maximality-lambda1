/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.OrbitSurface.DoubleArea
import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
import Bolza.ThetaFamily.Symmetry.PantsCongruence

/-! The measure on an open bank is the measure of that pant.
Changing the twist changes the cuff identifications and leaves the
two pants measure spaces available for transport. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsMeasure

open MeasureTheory Set
open HyperbolicPolygons.Hexagon (RightAngledHexagon)
open HyperbolicPants.Gluing (Pants left right left_isometry right_isometry)
open HyperbolicPants.Area (pantsArea)
open ThetaFamily.Double (Double incl)
open ThetaFamily.DoubleTopology (incl_continuous incl_closedEmbedding)
open ThetaFamily.DoubleDecomposition.PantsInterior (pantsCuffs)
open ThetaFamily.DoubleDecomposition.SewnSides (sewnSide incl_mem_sewnSide)
open ThetaFamily.Symmetry.PantsCongruence (seamReflection seamReflection_incl)
open ThetaFamily.OrbitSurface.DoubleVolumeData (sewnVolume)
open ThetaFamily.OrbitSurface.DoubleNativeVolume (closedDoubleNativeVolume)
open ThetaFamily.OrbitSurface.ClosedDouble (closedDoubleSurface closedDoubleHomeomorph)
open PaperSkeleton.Theta (Lengths Triple)

/-- Reflection across the seams exchanges the two hexagon summands of
pants area. -/
theorem pants_reflection_measurePreserving (H : RightAngledHexagon) :
    MeasurePreserving (seamReflection H) (pantsArea H) (pantsArea H) := by
  have hL : seamReflection H ∘ left H = right H :=
    funext (seamReflection_incl H false)
  have hR : seamReflection H ∘ right H = left H :=
    funext (seamReflection_incl H true)
  have h : Measurable (seamReflection H : Pants H → Pants H) :=
    (seamReflection H).continuous.measurable
  refine ⟨h, ?_⟩
  unfold pantsArea
  rw [Measure.map_add _ _ h,
    Measure.map_map h (left_isometry H).continuous.measurable,
    Measure.map_map h (right_isometry H).continuous.measurable, hL, hR, add_comm]

/-- On either open pant, the restricted sewn volume is exactly the
pushforward from that pant. -/
theorem incl_measurePreserving_inside (H : RightAngledHexagon) (t : Triple) (j : Bool)
    {B : Set (Pants H)} (hB : MeasurableSet B) (hInside : B ⊆ (pantsCuffs H)ᶜ) :
    MeasurePreserving (incl H t j) ((pantsArea H).restrict B)
      ((sewnVolume H t).restrict (incl H t j '' B)) := by
  let C := incl H t j '' B
  have hC : MeasurableSet C :=
    (incl_closedEmbedding H t j).measurableEmbedding.measurableSet_image.mpr hB
  have hPre : incl H t j ⁻¹' C = B :=
    preimage_image_eq _ (incl_closedEmbedding H t j).injective
  have hOther : incl H t (!j) ⁻¹' C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : incl H t (!j) x ∈ sewnSide H t j :=
      (Set.image_mono hInside) hx
    have he := ((incl_mem_sewnSide H t (!j) j x).mp hx').1
    cases j <;> simp at he
  have h (b : Bool) : Measurable (incl H t b) := (incl_continuous H t b).measurable
  have hVolume : sewnVolume H t = (pantsArea H).map (incl H t j) +
      (pantsArea H).map (incl H t (!j)) := by
    cases j
    · rfl
    · exact add_comm _ _
  refine ⟨h j, ?_⟩
  change (Measure.map (incl H t j) ((pantsArea H).restrict B)) = (sewnVolume H t).restrict C
  rw [hVolume, Measure.restrict_add, Measure.restrict_map (h j) hC,
    Measure.restrict_map (h (!j)) hC, hPre, hOther, Measure.restrict_empty,
    Measure.map_zero, add_zero]

/-- A pants map preserving pants area gives a measure-preserving map
on the two sewn doubles when it is the common map of both copies. -/
theorem sewn_twist_measurePreserving (H : RightAngledHexagon) (t u : Triple)
    (P : Pants H ≃ₜ Pants H) (F : Double H t ≃ₜ Double H u)
    (hP : MeasurePreserving P (pantsArea H) (pantsArea H))
    (hF : ∀ j x, F (incl H t j x) = incl H u j (P x)) :
    MeasurePreserving F (sewnVolume H t) (sewnVolume H u) := by
  have hM : Measurable F := F.continuous.measurable
  have hIncl (j : Bool) : Measure.map F ((pantsArea H).map (incl H t j)) =
      (pantsArea H).map (incl H u j) := by
    rw [Measure.map_map hM (incl_continuous H t j).measurable,
      show F ∘ incl H t j = incl H u j ∘ P from funext (hF j),
      ← Measure.map_map (incl_continuous H u j).measurable hP.measurable, hP.map_eq]
  refine ⟨hM, ?_⟩
  unfold sewnVolume
  rw [Measure.map_add _ _ hM, hIncl false, hIncl true]

/-- Move a sewn-double area identity back to the actual native closed
surfaces. -/
theorem closedDouble_twist_measurePreserving (l : Lengths) (t u : Triple)
    (F : Double (ThetaFamily.OrbitSurface.ConcreteAtlas.thetaHexagon l) t ≃ₜ
      Double (ThetaFamily.OrbitSurface.ConcreteAtlas.thetaHexagon l) u)
    (hF : MeasurePreserving F (closedDoubleNativeVolume l t) (closedDoubleNativeVolume l u)) :
    MeasurePreserving (((closedDoubleHomeomorph l t).trans F).trans
      (closedDoubleHomeomorph l u).symm)
      (PaperSkeleton.Model.volume (closedDoubleSurface l t))
      (PaperSkeleton.Model.volume (closedDoubleSurface l u)) := by
  have ht : MeasurePreserving (closedDoubleHomeomorph l t)
      (PaperSkeleton.Model.volume (closedDoubleSurface l t)) (closedDoubleNativeVolume l t) :=
    ⟨(closedDoubleHomeomorph l t).continuous.measurable, rfl⟩
  have hu : MeasurePreserving (closedDoubleHomeomorph l u)
      (PaperSkeleton.Model.volume (closedDoubleSurface l u)) (closedDoubleNativeVolume l u) :=
    ⟨(closedDoubleHomeomorph l u).continuous.measurable, rfl⟩
  exact (hu.symm (closedDoubleHomeomorph l u).toMeasurableEquiv).comp (hF.comp ht)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPantsMeasure
