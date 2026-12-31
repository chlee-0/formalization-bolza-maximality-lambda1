/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexFourierTrace

/-! Complete Chebyshev identification from the actual annular contour coefficients.
Complex-valued residuals are allowed: only the final expansion takes real parts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexChebyshevExpansion
open Set Complex MeasureTheory
open ThinPartVertexJoukowski (annulus map)
open ThinPartVertexContourCoefficients (coefficient realCoefficient)
open ThinPartVertexFourierTrace (trace)
abbrev TraceCircle := ThinPartVertexFourierTrace.Circle
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

theorem fourier_at (n : ℕ) (t : ℝ) :
    AddCircle.fourier (n:ℤ) (t : TraceCircle)=Complex.exp ((((n:ℝ)*t : ℝ) : ℂ)*I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem fourier_pair (n : ℕ) (t : ℝ) :
    AddCircle.fourier (n:ℤ) (t : TraceCircle)+AddCircle.fourier (-(n:ℤ)) (t : TraceCircle)=
      ((2*Real.cos ((n:ℝ)*t) : ℝ) : ℂ) := by
  rw [AddCircle.fourier_neg,fourier_at,Complex.exp_ofReal_mul_I]
  simp only [map_add,map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

/-- The undoubled zero coefficient is recovered by removing the duplicate zero
introduced by symmetric integer grouping. -/
theorem paired_term (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z) (n : ℕ) (t : ℝ) :
    (AddCircle.fourierCoeff (trace H rho hr hH) (n:ℤ)*AddCircle.fourier (n:ℤ) (t : TraceCircle)+
      AddCircle.fourierCoeff (trace H rho hr hH) (-(n:ℤ))*AddCircle.fourier (-(n:ℤ)) (t : TraceCircle)).re-
      (if n=0 then (coefficient H rho 0).re else 0)=
      realCoefficient H rho n*Real.cos ((n:ℝ)*t) := by
  rw [ThinPartVertexFourierTrace.fourierCoeff_neg _
    (ThinPartVertexFourierTrace.trace_neg H rho hr hH hinv),
    ←ThinPartVertexFourierTrace.coefficient_fourier H rho hr hH,
    ←mul_add,fourier_pair]
  by_cases hn : n=0
  · subst n
    simp only [realCoefficient,ite_true,Nat.cast_zero,zero_mul,Real.cos_zero,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.mul_re,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    norm_num
    <;> ring
  · simp only [realCoefficient,ite_eq_right hn,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    ring
  
/-- Genuine cosine expansion of the original trace, with its actual coefficients. -/
theorem cosine_hasSum (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) (t : ℝ) :
    HasSum (fun n : ℕ => realCoefficient H rho n*Real.cos ((n:ℝ)*t))
      (H (Complex.exp (t*I))).re := by
  have hf := ThinPartVertexFourierTrace.trace_hasSum H rho M hr hH hinv hM t
  have h := (Complex.hasSum_re hf.nat_add_neg).sub
    (hasSum_ite_eq (0:ℕ) (coefficient H rho 0).re)
  have hz : (AddCircle.fourierCoeff (trace H rho hr hH) (0:ℤ)*AddCircle.fourier 0 (t : TraceCircle)).re=
      (coefficient H rho 0).re := by
    rw [AddCircle.fourier_zero,mul_one]
    exact congrArg Complex.re (ThinPartVertexFourierTrace.coefficient_fourier H rho hr hH 0).symm
  simp only [Complex.add_re,hz,add_sub_cancel_right] at h
  convert h using 1
  funext n
  simpa only [Complex.add_re] using (paired_term H rho hr hH hinv n t).symm

/-- Regrouping a genuinely summable sequence gives the existing even/odd series. -/
theorem grouped_series (a : ℕ → ℝ) (x : ℝ)
    (h : Summable (fun n : ℕ => a n*ThinPartVertexGaussModes.mode n x)) :
    ThinPartVertexGaussSeries.series a x=∑' n : ℕ,a n*ThinPartVertexGaussModes.mode n x := by
  have he : Summable (fun n : ℕ => a (2*n)*ThinPartVertexGaussModes.mode (2*n) x) :=
    h.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b he;dsimp at he;omega)
  have ho : Summable (fun n : ℕ => a (2*n+1)*ThinPartVertexGaussModes.mode (2*n+1) x) :=
    h.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b he;dsimp at he;omega)
  unfold ThinPartVertexGaussSeries.series ThinPartVertexGaussSeries.term
  rw [he.tsum_add ho]
  exact tsum_even_add_odd (f:=fun n : ℕ => a n*ThinPartVertexGaussModes.mode n x) he ho

/-- The actual annular pullback is identified with the candidate Chebyshev series
on the full closed real interval. Neither an expansion nor a reality law is supplied. -/
theorem expansion (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hinv : ∀ z,H z⁻¹=H z)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) (x : ℝ) :
    (H (Complex.exp ((Real.arccos x)*I))).re=
      ThinPartVertexGaussSeries.series (realCoefficient H rho) x := by
  have h := cosine_hasSum H rho M hr hH hinv hM (Real.arccos x)
  change HasSum (fun n : ℕ => realCoefficient H rho n*ThinPartVertexGaussModes.mode n x) _ at h
  rw [grouped_series _ x h.summable]
  exact h.tsum_eq.symm

/-- Apply the identification to a literal affine Joukowski pullback. -/
theorem pullback_expansion (F : ℂ → ℂ) (a b rho M : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ (fun z => F (map a b z)) (annulus rho))
    (hM : ∀ z∈Metric.sphere 0 rho,‖F (map a b z)‖≤M)
    (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) :
    (F (((b-a)/2*x+(a+b)/2 : ℝ) : ℂ)).re=
      ThinPartVertexGaussSeries.series (realCoefficient (fun z => F (map a b z)) rho) x := by
  have h := expansion (fun z => F (map a b z)) rho M hr hH
    (ThinPartVertexJoukowski.pullback_inv F a b) hM x
  rw [ThinPartVertexJoukowski.unit_trace,Real.cos_arccos hx.1 hx.2] at h
  simpa only [add_comm] using h

end Bolza.ThinPartVertexChebyshevExpansion
