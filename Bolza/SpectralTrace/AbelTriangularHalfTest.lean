/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionTest
import Bolza.SpectralTrace.AbelInversionBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inverse Abel kernel of the triangular half-test used in finite pretrace. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Bolza.SpectralTrace.AbelTriangularHalfTest

open AbelInversionBasic (abel phi)
open AbelInversionTest (pointPairArg testQ testQ_eq_zero_of_lt)

/-- Use radius `R = 2*d` and coefficient `c = 1/(4*d²)` for the half-test. -/
def triangular (c R s : ℝ) : ℝ := c * max 0 (R - |s|)

theorem triangular_eq_zero {c R s : ℝ} (hs : R < |s|) : triangular c R s = 0 := by
  rw [triangular, max_eq_left (sub_nonpos.mpr hs.le), mul_zero]

/-- The derivative of the point-pair test away from the two endpoints. -/
theorem hasDerivAt_testQ {c R v : ℝ} (hR : 0 ≤ R) (hv : 0 < v)
    (hvR : v < pointPairArg R) :
    HasDerivAt (testQ (triangular c R)) (-c / Real.sqrt (v * (v + 4))) v := by
  have har : 1 < 1 + v / 2 := by linarith
  have hh : HasDerivAt (fun x : ℝ => 1 + x / 2) (1 / 2) v :=
    ((hasDerivAt_id v).div_const 2).const_add 1
  have hd := (Real.hasDerivAt_arcosh (mem_Ioi.mpr har)).comp v hh
  have hloc : testQ (triangular c R) =ᶠ[𝓝 v]
      (fun x => c * (R - Real.arcosh (1 + x / 2))) := by
    filter_upwards [Ioo_mem_nhds hv hvR] with x hx
    have hx1 : 1 < 1 + x / 2 := by linarith [hx.1]
    have hxR : 1 + x / 2 < Real.cosh R := by
      have ht := hx.2
      unfold pointPairArg at ht
      linarith
    have hs := Real.arcosh_nonneg hx1.le
    have hlt := (Real.arcosh_lt_arcosh (zero_lt_one.trans hx1)
      (zero_lt_one.trans_le (Real.one_le_cosh R))).2 hxR
    rw [Real.arcosh_cosh hR] at hlt
    rw [testQ, triangular, abs_of_nonneg hs, max_eq_right (sub_nonneg.mpr hlt.le)]
  have hsq : (1 + v / 2) ^ 2 - 1 = (v * (v + 4)) / 4 := by ring
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
  have hroot : Real.sqrt ((1 + v / 2) ^ 2 - 1) = Real.sqrt (v * (v + 4)) / 2 := by
    rw [hsq, Real.sqrt_div (by positivity), hsqrt4]
  have heq : c * (-((Real.sqrt ((1 + v / 2) ^ 2 - 1))⁻¹ * (1 / 2))) =
      -c / Real.sqrt (v * (v + 4)) := by
    rw [hroot]
    have hs : Real.sqrt (v * (v + 4)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    field_simp <;> ring
  rw [← heq]
  exact ((hd.const_sub R).const_mul c).congr_of_eventuallyEq hloc

/-- The upper endpoint of the support can be discarded in the Lebesgue integral. -/
theorem phi_eq_triangular_integral {c R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u)
    (huR : u < pointPairArg R) :
    phi (testQ (triangular c R)) u =
      (∫ v in Ioo u (pointPairArg R),
        c / Real.sqrt (v * (v + 4)) / Real.sqrt (v - u)) / Real.pi := by
  let U := pointPairArg R
  let Q := testQ (triangular c R)
  have hQ : ∀ v, U < v → Q v = 0 :=
    fun _ hv => testQ_eq_zero_of_lt (fun _ hs => triangular_eq_zero hs) hv
  have hcut :
      (∫ v in Ioi u, derivWithin Q (Ici 0) v / Real.sqrt (v - u)) =
      ∫ v in Ioc u U, derivWithin Q (Ici 0) v / Real.sqrt (v - u) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun v hv => ?_
    have hvU : U < v := lt_of_not_ge fun h => hv.2 ⟨hv.1, h⟩
    have heq : Q =ᶠ[𝓝 v] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hvU] with w hw
      exact hQ w hw
    have hd : HasDerivAt Q 0 v := (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq heq
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (hu.trans_lt hv.1)), hd.deriv, zero_div]
  change -(∫ v in Ioi u, derivWithin Q (Ici 0) v / Real.sqrt (v - u)) / Real.pi = _
  rw [hcut, integral_Ioc_eq_integral_Ioo, ← integral_neg]
  apply congrArg (· / Real.pi)
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv0 := hu.trans_lt hv.1
  have hd := hasDerivAt_testQ (c := c) hR hv0 hv.2
  change -(derivWithin Q (Ici 0) v / Real.sqrt (v - u)) = _
  unfold Q
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hv0), hd.deriv]
  ring

end Bolza.SpectralTrace.AbelTriangularHalfTest

#print axioms Bolza.SpectralTrace.AbelTriangularHalfTest.triangular_eq_zero
#print axioms Bolza.SpectralTrace.AbelTriangularHalfTest.hasDerivAt_testQ
#print axioms Bolza.SpectralTrace.AbelTriangularHalfTest.phi_eq_triangular_integral
