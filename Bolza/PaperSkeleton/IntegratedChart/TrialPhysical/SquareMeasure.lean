/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthEnergy
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The native hexagon measure is the sum of the four ruled-square
pushforwards, with the triangle's radial weight included. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure

open MeasureTheory
open scoped UpperHalfPlane ENNReal BigOperators
open LengthMap (HalfLengths openSq toC)
open SurfaceTheta.DoubleTrial.KleinDensity (coordinates denominator d)

private theorem chart_measurable (H : HalfLengths) (s : Option (Fin 3)) :
    Measurable (H.Φ s) := by
  have hc : Measurable coordinates := by
    unfold coordinates denominator d
    fun_prop
  exact toC.continuous.measurable.comp (hc.comp (H.Z_contDiff s).continuous.measurable)

theorem weight_measurable (H : HalfLengths) (s : Option (Fin 3)) :
    Measurable (fun x => ENNReal.ofReal (HalfLengths.ω s x * H.J s x)) := by
  have hz := (H.Z_contDiff s).continuous.measurable
  have hx := (H.X_continuous s).measurable
  have hy := (H.Y_continuous s).measurable
  have hw := (HalfLengths.ω_continuous s).measurable
  have hd : Measurable (fun x => d (H.Z s x)) := by unfold d; fun_prop
  have hcross : Measurable (fun x => LengthMap.cross (H.X s x) (H.Y s x)) := by
    unfold LengthMap.cross
    fun_prop
  have hj : Measurable (H.J s) :=
    (measurable_const.div (hd.mul (Real.continuous_sqrt.measurable.comp hd))).mul hcross
  exact ENNReal.measurable_ofReal.comp (hw.mul hj)

/-- The actual area measure in square parameters. -/
def area (H : HalfLengths) (s : Option (Fin 3)) : Measure (ℝ × ℝ) :=
  (volume.restrict openSq).withDensity (fun x => ENNReal.ofReal (HalfLengths.ω s x * H.J s x))

/-- Decompose the native restricted area, expressed in complex coordinates,
into the four weighted chart measures. -/
theorem map_area (H : HalfLengths) :
    Measure.map UpperHalfPlane.coe
        ((volume : Measure ℍ).restrict (HyperbolicPolygons.Area.region H.native)) =
      Measure.sum (fun s => (area H s).map (H.Φ s)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg UpperHalfPlane.measurable_coe, H.lintegral_region,
    lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_map hg (chart_measurable H s), area,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (weight_measurable H s)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun x => g (H.Φ s x))] <;> rfl

/-- Integrable scalar observables on the native hexagon pull back to
integrable weighted observables on the four open squares. -/
theorem integral_region (H : HalfLengths) (g : ℂ → ℝ)
    (hg : IntegrableOn (fun z : ℍ => g (z : ℂ)) (HyperbolicPolygons.Area.region H.native)) :
    (∀ s, IntegrableOn (fun x => HalfLengths.ω s x * H.J s x * g (H.Φ s x)) openSq) ∧
      (∫ z : ℍ in HyperbolicPolygons.Area.region H.native, g (z : ℂ)) =
        ∑ s, ∫ x in openSq, HalfLengths.ω s x * H.J s x * g (H.Φ s x) := by
  let ν := fun s => (area H s).map (H.Φ s)
  have hsum : Integrable g (Measure.sum ν) := by
    rw [← map_area H]
    exact UpperHalfPlane.measurableEmbedding_coe.integrable_map_iff.mpr hg
  have hν (s : Option (Fin 3)) : Integrable g (ν s) :=
    hsum.mono_measure (Measure.le_sum ν s)
  have hcomp (s : Option (Fin 3)) : Integrable (fun x => g (H.Φ s x)) (area H s) :=
    (hν s).comp_measurable (chart_measurable H s)
  have hfinite (s : Option (Fin 3)) :
      ∀ᵐ x ∂volume.restrict openSq, ENNReal.ofReal (HalfLengths.ω s x * H.J s x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hw (s : Option (Fin 3)) :
      (fun x => (ENNReal.ofReal (HalfLengths.ω s x * H.J s x)).toReal • g (H.Φ s x))
        =ᵐ[volume.restrict openSq] fun x => HalfLengths.ω s x * H.J s x * g (H.Φ s x) := by
    filter_upwards [ae_restrict_mem LengthMap.op_open.measurableSet] with x hx
    have hpos := mul_pos (LengthMap.ω_pos s hx) (H.J_pos s (LengthMap.op_sq hx))
    rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
  refine ⟨fun s => ((integrable_withDensity_iff_integrable_smul'
    (weight_measurable H s) (hfinite s)).mp (hcomp s)).congr (hw s), ?_⟩
  calc
    _ = ∫ z, g z ∂Measure.sum ν := by
      rw [← map_area H, UpperHalfPlane.measurableEmbedding_coe.integral_map]
    _ = ∑ s, ∫ z, g z ∂ν s := by rw [integral_sum_measure hsum, tsum_fintype]
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      change (∫ z, g z ∂Measure.map (H.Φ s) (area H s)) = _
      rw [integral_map (chart_measurable H s).aemeasurable (hν s).aestronglyMeasurable,
        area, integral_withDensity_eq_integral_toReal_smul (weight_measurable H s) (hfinite s)]
      exact integral_congr_ae (hw s)

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure.weight_measurable
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure.map_area
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareMeasure.integral_region
