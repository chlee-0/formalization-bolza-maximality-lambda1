/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexSchwarzWronskian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Euler representation satisfies the Gauss equation on its half-plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinPartVertexEulerGauss

open Complex Filter MeasureTheory Set Topology
open ThinPartVertexBetaMoments (beta kernel kernel_cast kernel_mul_pow)
open ThinPartVertexEulerIntegral (base_slit integrand integrand_integrable
  dIntegrand dIntegrand_integrable euler euler_hasDerivAt_integral euler_hasDerivAt_shift)

private def primitive (a b c : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (b : ℂ) * (1 - (t : ℂ)) ^ (↑(c-b) : ℂ) *
    (1 - (t : ℂ) * w) ^ (-(a : ℂ) - 1)

private def flux (a b c : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  ((b : ℂ) - (c : ℂ) * t) * integrand (a+1) b c w t +
    ((a : ℂ) + 1) * w * t * (1 - (t : ℂ)) * integrand (a+2) b c w t

private theorem cpow_succ (x s : ℂ) (hx : x ≠ 0) :
    x ^ s = x ^ (s - 1) * x := by
  calc
    x ^ s = x ^ (s - 1 + 1) := by rw [sub_add_cancel]
    _ = x ^ (s - 1) * x := by rw [cpow_add _ _ hx, cpow_one]

private theorem primitive_derivative (a b c : ℝ) (w : ℂ) (hw : w.re < 1)
    (t : ℝ) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (primitive a b c w) (flux a b c w t) t := by
  have hIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have htC : (t : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using ht.1))
  have h1C : 1 - (t : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr
    (Or.inl (by simpa using sub_pos.mpr ht.2))
  have hp := (hasDerivAt_id (t : ℂ)).cpow_const (c := (b : ℂ)) htC
  have hq := ((hasDerivAt_id (t : ℂ)).const_sub 1).cpow_const
    (c := (↑(c-b) : ℂ)) h1C
  have hr := (((hasDerivAt_id (t : ℂ)).mul_const w).const_sub 1).cpow_const
    (c := (-(a : ℂ) - 1)) (base_slit w hw t hIcc)
  convert ((hp.mul hq).mul hr).comp_ofReal using 1 <;> first | rfl | skip
  · unfold flux integrand
    rw [kernel_cast b (c-b) t hIcc]
    simp only [id_eq, mul_one, Pi.mul_apply, Pi.add_apply,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [cpow_succ (t : ℂ) (b : ℂ) (slitPlane_ne_zero htC),
      cpow_succ (1 - (t : ℂ)) ((c : ℂ) - (b : ℂ)) (slitPlane_ne_zero h1C)]
    simp only [show -(a : ℂ) - 1 = -(↑a + 1 : ℂ) by ring]
    norm_num
    ring

private theorem integral_flux (a b c : ℝ) (hb : 0 < b) (hcb : 0 < c-b)
    (w : ℂ) (hw : w.re < 1) : (∫ t in (0:ℝ)..1, flux a b c w t) = 0 := by
  have hPrim : ContinuousOn (primitive a b c w) (Icc (0 : ℝ) 1) := by
    have hp : Continuous (fun t : ℝ => (t : ℂ) ^ (b : ℂ)) :=
      continuous_ofReal_cpow_const (by simpa using hb)
    have hq : Continuous (fun t : ℝ => (1 - (t : ℂ)) ^ (↑(c-b) : ℂ)) := by
      have hu : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
      simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one] using
        (continuous_ofReal_cpow_const (y := (↑(c-b) : ℂ)) (by simpa using hcb)).comp
          hu
    intro t ht
    have hbase : ContinuousAt (fun u : ℝ => 1 - (u : ℂ) * w) t := by fun_prop
    have hr : ContinuousAt (fun u : ℝ => (1 - (u : ℂ) * w) ^ (-(a : ℂ) - 1)) t :=
      ContinuousAt.cpow (f := fun u : ℝ => 1 - (u : ℂ) * w)
        (g := fun _ : ℝ => -(a : ℂ) - 1) hbase continuousAt_const (base_slit w hw t ht)
    exact ((hp.continuousAt.mul hq.continuousAt).mul hr).continuousWithinAt
  have hint1 : IntervalIntegrable (fun t : ℝ =>
      ((b : ℂ) - (c : ℂ) * t) * integrand (a+1) b c w t) volume 0 1 :=
    (integrand_integrable (a+1) b c hb hcb w hw).continuousOn_mul (by fun_prop)
  have hint2 : IntervalIntegrable (fun t : ℝ =>
      ((a : ℂ) + 1) * w * t * (1 - (t : ℂ)) * integrand (a+2) b c w t) volume 0 1 :=
    (integrand_integrable (a+2) b c hb hcb w hw).continuousOn_mul (by fun_prop)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hPrim (fun t ht => primitive_derivative a b c w hw t ht) (hint1.add hint2)
  have hcb' : (c : ℂ) - (b : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hcb.ne'
  simpa [primitive, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.zero_cpow hcb'] using hFTC

/-- The Gauss differential equation for the same normalized Euler integral. -/
theorem euler_gauss (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hcb : 0 < c-b)
    (w : ℂ) (hw : w.re < 1) :
    w * (1-w) * deriv (deriv (euler a b c)) w +
      ((c : ℂ) - ((a : ℂ) + b + 1) * w) * deriv (euler a b c) w =
      (a : ℂ) * b * euler a b c w := by
  have hs : c+1-(b+1)=c-b := by ring
  have hB : beta (b+1) (c-b) = beta b (c-b)*b/c := by
    simpa [ascPochhammer_succ_eval, show b+(c-b)=c by ring] using
      ThinPartVertexBetaMoments.beta_nat_shift b (c-b) hb hcb 1
  have hBn : (beta b (c-b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ThinPartVertexBetaMoments.beta_pos _ _ hb hcb).ne'
  have hbn : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hcn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0<c by linarith).ne'
  have hloc : deriv (euler a b c) =ᶠ[𝓝 w] fun z =>
      (↑(a*b/c) : ℂ) * euler (a+1) (b+1) (c+1) z := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw] with z hz
    exact (euler_hasDerivAt_shift a b c ha hb hcb z hz).deriv
  have hd2 := (((euler_hasDerivAt_integral (a+1) (b+1) (c+1) (by linarith)
    (by linarith) (by linarith) w hw).const_mul (↑(a*b/c) : ℂ)).congr_of_eventuallyEq hloc).deriv
  have hsecond : deriv (deriv (euler a b c)) w =
      (a : ℂ) * (∫ t in (0:ℝ)..1, dIntegrand (a+1) (b+1) (c+1) w t) /
      (beta b (c-b) : ℂ) := by
    rw [hd2, hs, hB]
    push_cast
    field_simp [hBn, hbn, hcn]
  have hfirst := (euler_hasDerivAt_integral a b c ha hb hcb w hw).deriv
  let L := fun t : ℝ =>
    w * (1-w) * (a : ℂ) * dIntegrand (a+1) (b+1) (c+1) w t +
      ((c : ℂ) - ((a : ℂ) + b + 1) * w) * dIntegrand a b c w t -
      (a : ℂ) * b * integrand a b c w t
  have hL : (∫ t in (0:ℝ)..1, L t) = ∫ t in (0:ℝ)..1, -(a : ℂ) * flux a b c w t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have hIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hbase := slitPlane_ne_zero (base_slit w hw t hIcc)
    have hk := kernel_mul_pow b (c-b) t 1 ht.1
    simp only [pow_one, Nat.cast_one] at hk
    have hE0 : integrand a b c w t =
        (1 - (t : ℂ) * w)^2 * integrand (a+2) b c w t := by
      unfold integrand
      push_cast
      rw [show -(a : ℂ) = -(↑a + 2 : ℂ) + 2 by ring, cpow_add _ _ hbase, cpow_two]
      ring
    have hE1 : integrand (a+1) b c w t =
        (1 - (t : ℂ) * w) * integrand (a+2) b c w t := by
      unfold integrand
      push_cast
      rw [show -(↑a + 1 : ℂ) = -(↑a + 2 : ℂ) + 1 by ring, cpow_add _ _ hbase, cpow_one]
      ring
    have hE2 : integrand (a+1+1) (b+1) (c+1) w t =
        (t : ℂ) * integrand (a+2) b c w t := by
      unfold integrand
      rw [hs, ← hk, Complex.ofReal_mul, show a+1+1=a+2 by ring]
      ring
    simp only [L, dIntegrand, flux, Complex.ofReal_add, Complex.ofReal_one,
      hE0, hE1, hE2]
    ring
  have hz : (∫ t in (0:ℝ)..1, L t) = 0 := by
    rw [hL, intervalIntegral.integral_const_mul, integral_flux a b c hb hcb w hw, mul_zero]
  have hi0 := (integrand_integrable a b c hb hcb w hw).const_mul ((a : ℂ) * b)
  have hi1 := (dIntegrand_integrable a b c hb hcb w hw).const_mul
    ((c : ℂ) - ((a : ℂ) + b + 1) * w)
  have hi2 := (dIntegrand_integrable (a+1) (b+1) (c+1) (by linarith)
    (by linarith) w hw).const_mul (w * (1-w) * (a : ℂ))
  dsimp only [L] at hz
  rw [intervalIntegral.integral_sub (hi2.add hi1) hi0,
    intervalIntegral.integral_add hi2 hi1] at hz
  simp only [intervalIntegral.integral_const_mul] at hz
  rw [hsecond, hfirst, euler]
  field_simp [hBn]
  linear_combination hz

open ThinPartVertexChartConstants (a b c c2) in
open ThinPartVertexEulerIntegral (hEuler HEuler) in
/-- The vertex Wronskian of the actual Euler pair on its half-plane. -/
theorem vertex_wronskian (w : ℂ) (hw : w.re < 1) :
    ThinPartVertexSchwarzWronskian.normalized w =
      (1 - (c : ℂ)) / ThinPartVertexDensityFactor.power (1 - w) (c2 : ℂ) := by
  refine ThinPartVertexSchwarzWronskian.normalized_formula ?_ ?_ w hw
  · intro z hz
    have h := euler_gauss (17/48) (1/48) (7/8) (by norm_num) (by norm_num) (by norm_num) z hz
    norm_num [hEuler, a, b, c] at h ⊢
    exact h
  · intro z hz
    have h := euler_gauss (7/48) (23/48) (9/8) (by norm_num) (by norm_num) (by norm_num) z hz
    norm_num [HEuler, a, b, c] at h ⊢
    exact h

end Bolza.ThinPartVertexEulerGauss

#print axioms Bolza.ThinPartVertexEulerGauss.euler_gauss
#print axioms Bolza.ThinPartVertexEulerGauss.vertex_wronskian
