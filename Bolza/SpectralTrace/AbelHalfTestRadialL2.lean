/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestIntegralBound
import Bolza.SpectralTrace.AbelDistanceSupport
import Bolza.SpectralTrace.AbelHalfTestLogSquare
import Mathlib.MeasureTheory.Integral.Prod

/-! Square integrability in Lebesgue measure on the point-pair argument.
The native row still requires the hyperbolic radial area transport. -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelHalfTestRadialL2

open AbelInversionBasic (phi)
open AbelInversionTest (pointPairArg testQ)
open AbelTriangularHalfTest (triangular phi_eq_triangular_integral)
open AbelHalfTestIntegralBound (abs_phi_le)
open AbelHalfTestLogSquare (integrableOn_log_square)

/-- A jointly measurable integral represents the inverse on the nonnegative
point-pair arguments, including the cutoff and the centre. -/
theorem exists_measurable_phi {c R : ℝ} (hR : 0 ≤ R) :
    ∃ F : ℝ → ℝ, Measurable F ∧ ∀ u, 0 ≤ u → F u = phi (testQ (triangular c R)) u := by
  let U := pointPairArg R
  let domain : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < U}
  let value : ℝ × ℝ → ℝ := fun p =>
    c / Real.sqrt (p.2 * (p.2 + 4)) / Real.sqrt (p.2 - p.1)
  have hdomain : MeasurableSet domain :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hmeas : Measurable value := by unfold value; fun_prop
  let F : ℝ → ℝ := fun u => (∫ v : ℝ, domain.indicator value (u, v)) / Real.pi
  have hF : Measurable F :=
    ((hmeas.indicator hdomain).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable.div_const Real.pi
  refine ⟨F, hF, fun u hu => ?_⟩
  by_cases huU : u < U
  · rw [phi_eq_triangular_integral hR hu huU]
    have hi : (fun v : ℝ => domain.indicator value (u, v)) =
        (Ioo u U).indicator (fun v : ℝ => value (u, v)) := by
      funext v
      rfl
    dsimp only [F]
    rw [hi, integral_indicator measurableSet_Ioo]
  · have hcut : phi (testQ (triangular c R)) u = 0 :=
      AbelInversionPrimitive.phi_eq_zero_of_le
        (fun _ hv => AbelInversionTest.testQ_eq_zero_of_lt
          (fun _ hs => AbelTriangularHalfTest.triangular_eq_zero hs) hv) (le_of_not_gt huU)
    rw [hcut]
    change (∫ v : ℝ, domain.indicator value (u, v)) / Real.pi = 0
    have hz : (fun v : ℝ => domain.indicator value (u, v)) = fun _ => 0 := by
      funext v
      apply indicator_of_notMem
      intro hv
      change u < v ∧ v < U at hv
      exact huU (hv.1.trans hv.2)
    rw [hz, integral_zero, zero_div]

theorem integrableOn_phi_sq {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ => (phi (testQ (triangular c R)) u) ^ 2)
      (Ioo 0 (pointPairArg R)) := by
  let U := pointPairArg R
  have hU : 0 < U := by
    dsimp [U, pointPairArg]
    linarith [Real.one_lt_cosh.mpr hR.ne']
  obtain ⟨F, hF, hbind⟩ := exists_measurable_phi (c := c) hR.le
  let C : ℝ := c / (2 * Real.pi)
  have hC : 0 ≤ C := by positivity
  have hmaj := (integrableOn_log_square hU).const_mul (C ^ 2)
  have hF2 : IntegrableOn (fun u => (F u) ^ 2) (Ioo 0 U) := by
    refine hmaj.mono' (hF.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hbind u hu.1.le]
    have hb := abs_phi_le hc hR.le hu.1 hu.2
    have hscaled : |phi (testQ (triangular c R)) u| ≤ C * (2 + Real.log (U / u)) := by
      convert hb using 1
      unfold C U
      ring
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hscaled 2
  exact hF2.congr_fun (fun u hu => congrArg (fun x : ℝ => x ^ 2) (hbind u hu.1.le))
    measurableSet_Ioo

end Bolza.SpectralTrace.AbelHalfTestRadialL2

#print axioms Bolza.SpectralTrace.AbelHalfTestRadialL2.integrableOn_phi_sq

#print axioms Bolza.SpectralTrace.AbelHalfTestRadialL2.exists_measurable_phi
