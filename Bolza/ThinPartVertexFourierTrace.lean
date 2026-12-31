/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexContourCoefficients
public import Mathlib.Analysis.Fourier.AddCircle

/-! Identify the genuine annular coefficients with the Fourier coefficients of
its continuous unit-circle trace. The circle carries probability Haar measure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexFourierTrace
open Set Complex MeasureTheory
open ThinPartVertexJoukowski (annulus)
open ThinPartVertexContourCoefficients (coefficient realCoefficient)
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Circle := AddCircle (2*Real.pi)

theorem circle_coe (t : ℝ) :
    (AddCircle.toCircle (t : Circle) : ℂ)=Complex.exp (t*I) := by
  rw [←AddCircle.fourier_one,AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem unit_mem (rho : ℝ) (hr : 1<rho) (x : Circle) :
    (AddCircle.toCircle x : ℂ)∈annulus rho := by
  rw [annulus,Set.mem_ofPred_eq,Circle.norm_coe]
  exact ⟨(inv_le_one₀ (by linarith : 0<rho)).mpr hr.le,hr.le⟩

def trace (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) : C(Circle,ℂ) where
  toFun x := H (AddCircle.toCircle x)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (g:=H) (f:=fun x : Circle => (AddCircle.toCircle x : ℂ))
      (hH _ (unit_mem rho hr x)).continuousAt
      ((continuous_induced_dom.comp AddCircle.continuous_toCircle).continuousAt)

theorem trace_coe (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (t : ℝ) :
    trace H rho hr hH (t : Circle)=H (Complex.exp (t*I)) := by
  change H (AddCircle.toCircle (t : Circle))=_
  rw [circle_coe]

theorem fourier_nat (n : ℕ) (x : Circle) :
    AddCircle.fourier (n:ℤ) x=(AddCircle.toCircle x : ℂ)^n := by
  induction n with
  | zero => simp
  | succ n hn => simp only [Nat.cast_add,Nat.cast_one,AddCircle.fourier_add,
      AddCircle.fourier_one,pow_succ,hn]

theorem fourier_neg_nat (n : ℕ) (x : Circle) :
    AddCircle.fourier (-(n:ℤ)) x=((AddCircle.toCircle x : ℂ)^n)⁻¹ := by
  rw [AddCircle.fourier_neg,fourier_nat,map_pow,←Circle.coe_inv_eq_conj,
    Circle.coe_inv,inv_pow]

/-- The normalized contour and probability-Haar Fourier conventions agree exactly. -/
theorem coefficient_fourier (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (n : ℕ) :
    coefficient H rho n=AddCircle.fourierCoeff (trace H rho hr hH) (n:ℤ) := by
  rw [(ThinPartVertexContourCoefficients.unit_radius H rho hr hH n).2,
    coefficient,AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add,one_div]
  unfold circleIntegral
  simp only [deriv_circleMap,smul_eq_mul]
  have he (t : ℝ) : circleMap 0 1 t=Complex.exp (t*I) := by simp [circleMap]
  have hz (t : ℝ) : (AddCircle.toCircle (t : Circle) : ℂ)≠0 := by
    apply norm_ne_zero_iff.mp
    rw [Circle.norm_coe]
    norm_num
  have hi : (fun t : ℝ => circleMap 0 1 t*I*
      (((circleMap 0 1 t)^(n+1))⁻¹*H (circleMap 0 1 t)))=
      (fun t : ℝ => I*(AddCircle.fourier (-(n:ℤ)) (t : Circle)*trace H rho hr hH t)) := by
    funext t
    rw [he,←circle_coe,fourier_neg_nat]
    change _=I*(((AddCircle.toCircle (t : Circle) : ℂ)^n)⁻¹*H (AddCircle.toCircle (t : Circle)))
    rw [pow_succ,mul_inv_rev]
    field_simp [hz t]
  rw [hi,intervalIntegral.integral_const_mul]
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- Inversion symmetry is inherited by the continuous trace. -/
theorem trace_neg (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z) (x : Circle) :
    trace H rho hr hH (-x)=trace H rho hr hH x := by
  change H (AddCircle.toCircle (-x))=H (AddCircle.toCircle x)
  rw [AddCircle.toCircle_neg,Circle.coe_inv,hinv]

/-- Negative Fourier coefficients equal the positive ones by Haar inversion. -/
theorem fourierCoeff_neg (f : C(Circle,ℂ)) (heven : ∀ x,f (-x)=f x) (n : ℤ) :
    AddCircle.fourierCoeff f (-n)=AddCircle.fourierCoeff f n := by
  unfold AddCircle.fourierCoeff
  rw [←integral_neg_eq_self (fun x : Circle => AddCircle.fourier (-(-n)) x • f x)
    AddCircle.haarAddCircle]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [AddCircle.fourier_apply,smul_neg,AddCircle.toCircle_neg,heven,
    neg_neg,neg_smul,AddCircle.toCircle_neg]

/-- Actual annular estimates give absolute summability of every integer mode. -/
theorem coefficients_summable (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) :
    Summable (AddCircle.fourierCoeff (trace H rho hr hH)) := by
  have hg : Summable (fun n : ℕ => M*(rho⁻¹)^n) :=
    (summable_geometric_of_abs_lt_one (by
      rw [abs_of_pos (inv_pos.mpr (by linarith : 0<rho))]
      exact (inv_lt_one₀ (by linarith : 0<rho)).mpr hr)).mul_left M
  have hp : Summable (fun n : ℕ => AddCircle.fourierCoeff (trace H rho hr hH) (n:ℤ)) := by
    apply Summable.of_norm_bounded hg
    intro n
    rw [←coefficient_fourier H rho hr hH]
    exact ThinPartVertexContourCoefficients.coefficient_bound H rho M hr hM n
  apply Summable.of_nat_of_neg hp
  simpa only [fourierCoeff_neg _ (trace_neg H rho hr hH hinv)] using hp

/-- Complete Fourier representation of the actual trace, not merely convergence
of a constructed candidate series. No disk extension or reality law is used. -/
theorem trace_hasSum (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) (t : ℝ) :
    HasSum (fun n : ℤ => AddCircle.fourierCoeff (trace H rho hr hH) n * AddCircle.fourier n (t : Circle))
      (H (Complex.exp (t*I))) := by
  simpa only [smul_eq_mul,trace_coe] using
    AddCircle.hasSum_fourier_series_apply_of_summable (f:=trace H rho hr hH)
      (coefficients_summable H rho M hr hH hinv hM) (t : Circle)

end Bolza.ThinPartVertexFourierTrace
