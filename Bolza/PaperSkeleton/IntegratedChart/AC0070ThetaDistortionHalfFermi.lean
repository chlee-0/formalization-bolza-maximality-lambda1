/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear
import Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand
import Bolza.PaperSkeleton.MetricPants.BolzaCollarArea
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The half-collar calculation uses outward radius in each reference
pant. The area and shear here concern the cylinder coordinates with
one angular period. Local transport identifies this measure with the
embedded pants bands. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi

open MeasureTheory Set Real
open ThinPartCollarCylinder (Cylinder area)
open PaperSkeleton.Theta (Point)
open PaperSkeleton.WPLeaf (bolzaLength bolzaRatio)
open ThinPartEdgePrimitive (phase)
open AC0070ThetaDistortionShear (shearCoefficient)
open scoped ENNReal

/-- The two cut pants both use positive outward radius in their open
half-bands. The cuff and outer circle are excluded. -/
def openHalfStrip (w : ℝ) : Set Cylinder := Ioo 0 w ×ˢ univ

theorem measurable_openHalfStrip (w : ℝ) : MeasurableSet (openHalfStrip w) :=
  measurableSet_Ioo.prod MeasurableSet.univ

/-- Area of one outward half-band with cuff length h. -/
theorem openHalfStrip_area {ell w : ℝ} (hEll : 0 ≤ ell) (hw : 0 ≤ w) :
    area ell (openHalfStrip w) = ENNReal.ofReal (ell * sinh w) := by
  have hProj := ThinPartFermiVolume.projection_measurePreserving ell
  have hMeas := measurable_openHalfStrip w
  rw [← hProj.map_eq, Measure.map_apply hProj.measurable hMeas,
    Measure.restrict_apply (hProj.measurable hMeas)]
  have hPre : ThinPartFermiVolume.projection ⁻¹' openHalfStrip w ∩ ThinPartFermiVolume.fundamental =
      Ioo 0 w ×ˢ Ioc 0 1 := by
    ext q
    simp [openHalfStrip, ThinPartFermiVolume.projection, ThinPartFermiVolume.fundamental]
  rw [hPre, ThinPartFermiVolume.area_product, Measure.prod_prod, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one, ThinPartFermiVolume.radialArea,
    withDensity_apply _ measurableSet_Ioo]
  have hc : Continuous fun x : ℝ => ell * cosh x := continuous_const.mul continuous_cosh
  have hi : IntegrableOn (fun x : ℝ => ell * cosh x) (Ioo 0 w) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg hEll (cosh_pos x).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hasDerivAt_sinh x).const_mul ell)
    (hc.intervalIntegrable 0 w)
  rw [h, sinh_zero, mul_zero, sub_zero]

/-- Two half-bands have the area budget that enters the collar
estimate. Only the reference cuff length is used. -/
theorem reference_two_half_areas_lt :
    ((area bolzaLength).restrict (openHalfStrip (9 / 16))).real univ +
      ((area bolzaLength).restrict (openHalfStrip (9 / 16))).real univ < (3.64 : ℝ) := by
  have h := PaperSkeleton.MetricPants.BolzaCollarArea.reference_area_lt
    BolzaFN.length_pos.le le_rfl
  have hNonneg : 0 ≤ bolzaLength * sinh (9 / 16) :=
    mul_nonneg BolzaFN.length_pos.le (sinh_nonneg_iff.mpr (by norm_num))
  simp only [Measure.real_def, Measure.restrict_apply_univ,
    openHalfStrip_area BolzaFN.length_pos.le (by norm_num : (0 : ℝ) ≤ 9 / 16),
    ENNReal.toReal_ofReal hNonneg]
  linarith

/-- The half-twist in normalized angle. Radius is still physical
outward arclength. -/
def outwardShear (ell w a : ℝ) (q : Cylinder) : Cylinder :=
  (q.1, q.2 + ((TwistHalfBand.halfShift w a q.1 / ell : ℝ) : UnitAddCircle))

/-- The normalized angular half-twist preserves the weighted Fermi
measure at every positive radius. -/
theorem outwardShear_measurePreserving (ell w a : ℝ) :
    MeasurePreserving (outwardShear ell w a) ((area ell).restrict (openHalfStrip w))
      ((area ell).restrict (openHalfStrip w)) := by
  let μ := ThinPartFermiVolume.radialArea ell
  let ν : Measure UnitAddCircle := volume
  let S := outwardShear ell w a
  let H := openHalfStrip w
  letI : SFinite μ := by
    unfold μ ThinPartFermiVolume.radialArea
    infer_instance
  have hShift : Continuous (fun r : ℝ => TwistHalfBand.halfShift w a r / ell) :=
    (continuous_iff_continuousAt.mpr fun r =>
      (TwistHalfBand.halfShift_hasDerivAt w a r).continuousAt).div_const _
  have hS : Measurable S := measurable_fst.prodMk
    (measurable_snd.add (((AddCircle.continuous_mk' 1).comp hShift).measurable.comp measurable_fst))
  have hProd : MeasurePreserving S (μ.prod ν) (μ.prod ν) := by
    refine ⟨hS, Measure.ext fun E hE => ?_⟩
    rw [Measure.map_apply hS hE, Measure.prod_apply (hS hE), Measure.prod_apply hE]
    refine lintegral_congr fun r => ?_
    let c := ((TwistHalfBand.halfShift w a r / ell : ℝ) : UnitAddCircle)
    let A := Prod.mk r ⁻¹' E
    have hA : MeasurableSet A := hE.preimage (measurable_const.prodMk measurable_id)
    have hRight := measurePreserving_add_right ν c
    change ν ((fun s : UnitAddCircle => s + c) ⁻¹' A) = ν A
    rw [← Measure.map_apply hRight.measurable hA, hRight.map_eq]
  have h := hProd.restrict_preimage (measurable_openHalfStrip w)
  change MeasurePreserving S ((μ.prod ν).restrict (S ⁻¹' H)) ((μ.prod ν).restrict H) at h
  have hPre : S ⁻¹' H = H := by ext q; rfl
  rw [hPre] at h
  rw [ThinPartFermiVolume.cylinder_area_product]
  exact h

/-- In the outward Fermi frame, each pant uses the same off-diagonal
entry, the negative of the signed-cylinder coefficient. -/
theorem outward_shear_entry (p : Point) (i : Fin 3) (r : ℝ) :
    HasDerivAt (TwistHalfBand.halfShift (9 / 16)
      (bolzaLength * (p.ratios i - bolzaRatio) / 2))
      (-shearCoefficient p i / cosh r) r := by
  apply (TwistHalfBand.halfShift_hasDerivAt _ _ r).congr_deriv
  rw [shearCoefficient]
  have hp : phase (9 / 16) ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 0.5348).trans ReferenceTwistCalibration.phase_lower).ne'
  field_simp [hp, (cosh_pos r).ne'] <;> ring

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionHalfFermi
