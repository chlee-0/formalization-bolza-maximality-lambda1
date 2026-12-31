/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCollarArea
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi
import Bolza.PaperSkeleton.MetricPants.CutCollarLift
import Bolza.ThetaFamily.Dumbbell.RealizeMarkedCuts
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCylinderArea

open Set MeasureTheory
open PaperSkeleton.Model (Surface systole)
open PaperSkeleton.ClosedGeodesics (AxisData translationLength)
open PaperSkeleton.MetricPants.CutCollarLift (signedRadius)
open PaperSkeleton.MetricPants.SystolicTubeChart (nativeMap nativeMap_injOn)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThinPartCollarCylinder (Cylinder area)
open ThinPartFermiVolume (radialArea cylinder_area_product)
open AC0070ThetaDistortionCollarArea (collarStrip nativeMap_measurePreserving)
open AC0070ThetaDistortionHalfFermi (openHalfStrip)
open scoped UpperHalfPlane

private def radialMotion (b : Bool) : ℝ ≃ₜ ℝ :=
  if b then Homeomorph.refl ℝ else Homeomorph.neg ℝ

private theorem radialMotion_area (ell : ℝ) (b : Bool) :
    MeasurePreserving (radialMotion b) (radialArea ell) (radialArea ell) := by
  cases b
  · let N := Homeomorph.neg ℝ
    have hN := Measure.measurePreserving_neg (MeasureTheory.volume : Measure ℝ)
    have hm : Measurable N := N.continuous.measurable
    refine ⟨hm, Measure.ext fun S hS => ?_⟩
    change Measure.map N (radialArea ell) S = radialArea ell S
    rw [Measure.map_apply hm hS, radialArea, withDensity_apply _ (hm hS), withDensity_apply _ hS]
    have he := hN.setLIntegral_comp_preimage_emb N.measurableEmbedding
      (fun r : ℝ => ENNReal.ofReal (ell * Real.cosh r)) S
    change (∫⁻ a in N ⁻¹' S, ENNReal.ofReal (ell * Real.cosh (-a))) = _ at he
    simpa only [Real.cosh_neg] using he
  · exact MeasurePreserving.id _

private def angularMotion (c : ℝ) (b : Bool) : UnitAddCircle ≃ₜ UnitAddCircle :=
  (if b then Homeomorph.neg UnitAddCircle else Homeomorph.refl UnitAddCircle).trans
    (Homeomorph.addLeft (c : UnitAddCircle))

private theorem angularMotion_area (c : ℝ) (b : Bool) :
    MeasurePreserving (angularMotion c b) (MeasureTheory.volume : Measure UnitAddCircle)
      MeasureTheory.volume := by
  cases b
  · change MeasurePreserving (fun s : UnitAddCircle => (c : UnitAddCircle) + s)
      MeasureTheory.volume MeasureTheory.volume
    simpa only [add_comm] using
      measurePreserving_add_right (MeasureTheory.volume : Measure UnitAddCircle) (c : UnitAddCircle)
  · change MeasurePreserving (fun s : UnitAddCircle => (c : UnitAddCircle) + -s)
      MeasureTheory.volume MeasureTheory.volume
    simpa only [sub_eq_add_neg] using
      (MeasureTheory.volume : Measure UnitAddCircle).measurePreserving_sub_left (c : UnitAddCircle)

/-- Convert outward radius and the model period-one phase to the signed
coordinates of the fixed native reference collar. -/
def bankCoordinates (radial angular : Bool) (c : ℝ) : Cylinder ≃ₜ Cylinder :=
  (radialMotion radial).prodCongr (angularMotion c angular)

theorem bankCoordinates_apply (radial angular : Bool) (c r s : ℝ) :
    bankCoordinates radial angular c (r, (s : UnitAddCircle)) =
      (signedRadius radial r, ((c + angularSign angular * s : ℝ) : UnitAddCircle)) := by
  cases radial <;> cases angular <;>
    simp [bankCoordinates, radialMotion, angularMotion, signedRadius, angularSign,
      AddCircle.coe_add, AddCircle.coe_neg]

theorem bankCoordinates_measurePreserving (ell : ℝ) (radial angular : Bool) (c : ℝ) :
    MeasurePreserving (bankCoordinates radial angular c) (area ell) (area ell) := by
  have hR := radialMotion_area ell radial
  have hA := angularMotion_area c angular
  rw [cylinder_area_product]
  refine ⟨(bankCoordinates radial angular c).continuous.measurable, ?_⟩
  change Measure.map (Prod.map (radialMotion radial) (angularMotion c angular)) _ = _
  rw [← Measure.map_prod_map _ _ hR.measurable hA.measurable, hR.map_eq, hA.map_eq]

private theorem image_half_subset (radial angular : Bool) (c w : ℝ) (hw : 0 < w) :
    bankCoordinates radial angular c '' openHalfStrip w ⊆ collarStrip w := by
  rintro _ ⟨⟨r, a⟩, ha, rfl⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [bankCoordinates_apply]
  have h : 0 < r ∧ r < w := ha.1
  refine ⟨?_, mem_univ _⟩
  cases radial
  · exact ⟨neg_lt_neg h.2, (neg_lt_zero.mpr h.1).trans hw⟩
  · exact ⟨(neg_lt_zero.mpr hw).trans h.1, h.2⟩

/-- The native readout of one reference bank preserves its physical half-strip area. -/
theorem fixed_bank_measurePreserving {X : Surface} {g : X.group} (A : AxisData X g)
    {w : ℝ} (hw : 0 < w) (hWidth : 2 * w + translationLength X g / 2 < (systole X).toReal)
    (radial angular : Bool) (c : ℝ) :
    MeasurePreserving (nativeMap A ∘ bankCoordinates radial angular c)
      ((area (translationLength X g)).restrict (openHalfStrip w))
      ((PaperSkeleton.Model.volume X).restrict ((nativeMap A ∘ bankCoordinates radial angular c) '' openHalfStrip w)) := by
  let C := bankCoordinates radial angular c
  have hC := (bankCoordinates_measurePreserving (translationLength X g) radial angular c).restrict_image_emb
    C.measurableEmbedding (openHalfStrip w)
  have h := nativeMap_measurePreserving A hWidth
  have hOpen : IsOpen (C '' openHalfStrip w) := C.isOpenMap _
    (isOpen_Ioo.prod isOpen_univ)
  have hImage := (PaperSkeleton.MetricPants.SystolicTubeChart.nativeMap_open A) _ hOpen
  have hSub : collarStrip w ⊆ Icc (-w) w ×ˢ (univ : Set UnitAddCircle) := by
    intro q hq
    change q.1 ∈ Ioo (-w) w ∧ q.2 ∈ (univ : Set UnitAddCircle) at hq
    exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2⟩
  have hInj : InjOn (nativeMap A) (collarStrip w) :=
    (nativeMap_injOn A hWidth).mono hSub
  have hRestr := ThinPartCollarVolume.restrict_injective_image (nativeMap A)
    (area (translationLength X g)) (PaperSkeleton.Model.volume X) (collarStrip w) (C '' openHalfStrip w)
    (nativeMap A '' collarStrip w) h.measurable hInj rfl h
    (image_half_subset radial angular c w hw) hImage.measurableSet
  simpa only [Set.image_comp] using hRestr.comp hC

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionBankCylinderArea
