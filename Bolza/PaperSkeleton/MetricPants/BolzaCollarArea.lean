/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CoarseCompactReduction.FermiStripArea
import Bolza.PaperSkeleton.BolzaFN.Point
import Bolza.PaperSkeleton.MetricPants.SystolicCuffVolume
import Bolza.ThinPartCollarVolume
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact area of the Fermi cylinder and its bound for the reference cuffs. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaCollarArea

open Set MeasureTheory Real
open scoped ENNReal UpperHalfPlane

/-- The native metric measure of the open Fermi strip equals the area of
one angular period of the corresponding Fermi plane strip. -/
theorem metric_strip_area (ell w : ℝ) (hell : 0 < ell) (hw : 0 ≤ w) :
    letI : NeZero ell := ⟨hell.ne'⟩
    ThinPartFermiMetricVolume.metricVolume ell (ThinPartEmbeddedCollar.strip ell w) =
      ENNReal.ofReal (2 * ell * sinh w) := by
  letI : NeZero ell := ⟨hell.ne'⟩
  let S : Set ThinPartCollarCylinder.Cylinder := Ioo (-w) w ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  let e := ThinPartFermiQuotient.cylinderHomeomorph ell hell.ne'
  have hE : e ⁻¹' S = ThinPartEmbeddedCollar.strip ell w := by
    ext q
    change ((e q).1 ∈ Ioo (-w) w ∧ (e q).2 ∈ (univ : Set UnitAddCircle)) ↔
      -w < (e q).1 ∧ (e q).1 < w
    simp only [mem_univ, and_true, mem_Ioo]
  have hm := ThinPartFermiQuotient.cylinderHomeomorph_measurePreserving ell hell
  have hArea : ThinPartCollarCylinder.area ell S =
      ThinPartFermiQuotient.area ell (e ⁻¹' S) := by
    rw [← hm.map_eq, Measure.map_apply hm.measurable hS]
  have hp := ThinPartFermiVolume.projection_measurePreserving ell
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell, ← hE, ← hArea,
    ← hp.map_eq, Measure.map_apply hp.measurable hS, Measure.restrict_apply (hp.measurable hS)]
  have hStrip :
      ThinPartFermiVolume.projection ⁻¹' S ∩ ThinPartFermiVolume.fundamental =
        CoarseCompactReduction.FermiStripArea.strip w := by
    ext p
    simp [S, ThinPartFermiVolume.projection, ThinPartFermiVolume.fundamental,
      CoarseCompactReduction.FermiStripArea.strip]
  rw [hStrip]
  exact CoarseCompactReduction.FermiStripArea.strip_area hell.le hw

private theorem reference_length_lt : WPLeaf.bolzaLength < 153 / 50 := by
  let x := exp (153 / 100)
  have hCube : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    norm_num
  have hPower : (4.48 : ℝ) ^ 2 < exp (3 / 2) ^ 2 := by
    rw [hCube]
    calc
      _ < (2.71828 : ℝ) ^ 3 := by norm_num
      _ < exp 1 ^ 3 := pow_lt_pow_left₀
        (by linarith only [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  have hExp : (4.48 : ℝ) < exp (3 / 2) := by
    by_contra! h
    exact (not_le_of_gt hPower) (pow_le_pow_left₀ (exp_pos _).le h 2)
  have hX : (4.614 : ℝ) ≤ x := by
    calc
      _ ≤ 4.48 * 1.03 := by norm_num
      _ ≤ exp (3 / 2) * exp (3 / 100) :=
        mul_le_mul hExp.le (by linarith only [Real.add_one_le_exp (3 / 100)])
          (by norm_num) (exp_pos _).le
      _ = x := by rw [← exp_add]; norm_num [x]
  have hx : 0 < x := exp_pos _
  have hdiff : (4.614 : ℝ) + (4.614 : ℝ)⁻¹ ≤ x + x⁻¹ := by
    have hEq : x + x⁻¹ - (4.614 + (4.614 : ℝ)⁻¹) =
        (x - 4.614) * (x * 4.614 - 1) / (x * 4.614) := by
      field_simp [hx.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hEq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hX) (by linarith only [hX]))
      (mul_nonneg hx.le (by norm_num))
  have hs : sqrt 2 < (1.415 : ℝ) := by
    nlinarith [BolzaFN.root_sq, sqrt_nonneg (2 : ℝ)]
  have hc : cosh BolzaFN.a < cosh (153 / 100) := by
    rw [BolzaFN.cosh_a, BolzaFN.C, cosh_eq, exp_neg]
    change 1 + sqrt 2 < (x + x⁻¹) / 2
    norm_num at hdiff
    linarith only [hs, hdiff]
  have ha := cosh_lt_cosh.mp hc
  rw [abs_of_pos BolzaFN.a_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 153 / 100)] at ha
  rw [BolzaFN.length_eq]
  linarith only [ha]

private theorem width_sinh_lt : sinh (9 / 16) < (0.594 : ℝ) := by
  let x := exp (9 / 16)
  have hx : 0 < x := exp_pos _
  have hPower : x ^ 16 < (1.756 : ℝ) ^ 16 := by
    have hEq : x ^ 16 = exp 1 ^ 9 := by
      unfold x
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      norm_num
    rw [hEq]
    calc
      _ < (2.7182818286 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      _ < _ := by norm_num
  have hX : x < (1.756 : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hPower) (pow_le_pow_left₀ (by norm_num) h 16)
  have hInv : (1.756 : ℝ)⁻¹ ≤ x⁻¹ := inv_anti₀ hx hX.le
  rw [sinh_eq, exp_neg]
  change (x - x⁻¹) / 2 < (0.594 : ℝ)
  norm_num at hInv
  linarith only [hX, hInv]

/-- The fixed half-width has hyperbolic area below the collar budget
whenever the core length is at most the reference cuff length. -/
theorem reference_area_lt {ell : ℝ} (hEll : 0 ≤ ell) (hRef : ell ≤ WPLeaf.bolzaLength) :
    2 * ell * sinh (9 / 16) < (3.64 : ℝ) := by
  calc
    _ ≤ 2 * ell * 0.594 :=
      mul_le_mul_of_nonneg_left width_sinh_lt.le (mul_nonneg (by norm_num) hEll)
    _ ≤ 2 * (153 / 50 : ℝ) * 0.594 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRef.trans reference_length_lt.le) (by norm_num)) (by norm_num)
    _ < _ := by norm_num

open Model ClosedGeodesics Straightening.Simplicity in
open ThinPartEmbeddedCollar ThinPartUniformizingAction ThinPartConjugatedAction in
/-- The collar budget holds for the image of the actual strip in the original
surface, with the systolic separation and reference cuff length hypotheses. -/
theorem native_area_lt {X : Surface} {g : X.group} (A : AxisData X g)
    (hWidth : 2 * (9 / 16 : ℝ) + translationLength X g / 2 < (systole X).toReal)
    (hLength : translationLength X g ≤ WPLeaf.bolzaLength) :
    let ell := translationLength X g
    letI : NeZero ell := ⟨A.positive.ne'⟩
    let E := nativeSL2 A.matrix
    let Δ := conjugated X.group E
    let F := X.quotient ∘ quotientHomeomorph X.group E ∘
      ambientMap ell Δ (SystolicCuffVolume.period_le A)
    (Model.volume X).real (F '' strip ell (9 / 16)) < (3.64 : ℝ) := by
  let ell := translationLength X g
  letI : NeZero ell := ⟨A.positive.ne'⟩
  let E := nativeSL2 A.matrix
  let Δ := conjugated X.group E
  let F := X.quotient ∘ quotientHomeomorph X.group E ∘
    ambientMap ell Δ (SystolicCuffVolume.period_le A)
  let S := strip ell (9 / 16)
  change (Model.volume X).real (F '' S) < _
  have hm : MeasurePreserving F ((ThinPartFermiMetricVolume.metricVolume ell).restrict S)
      ((Model.volume X).restrict (F '' S)) := SystolicCuffVolume.native_measurePreserving A hWidth
  have h := congrArg (fun μ : Measure X.carrier => μ univ) hm.map_eq
  have hArea : (Model.volume X) (F '' S) = ThinPartFermiMetricVolume.metricVolume ell S := by
    simpa only [Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] using h.symm
  rw [Measure.real_def, hArea, metric_strip_area ell (9 / 16) A.positive (by norm_num),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) A.positive.le)
      (sinh_nonneg_iff.mpr (by norm_num)))]
  exact reference_area_lt A.positive.le hLength

end Bolza.PaperSkeleton.MetricPants.BolzaCollarArea

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaCollarArea.metric_strip_area
#print axioms Bolza.PaperSkeleton.MetricPants.BolzaCollarArea.reference_area_lt
#print axioms Bolza.PaperSkeleton.MetricPants.BolzaCollarArea.native_area_lt
