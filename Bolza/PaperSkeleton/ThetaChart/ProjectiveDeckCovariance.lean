/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.BoundaryAgreement
import Bolza.WPNativeBeltramiDifferential
import Bolza.WPNativeQuadraticPullback

/-! Deck covariance of a lifted coefficient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance

open Complex Filter Set Topology
open BoundaryAgreement (den_ne real_im)
open WPNativeBeltramiDifferential (antiPart linearPart decomposition)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped ComplexConjugate UpperHalfPlane

local notation "M" => BoundaryAgreement.real

/-- The derivative of a real Möbius map. -/
theorem hasDerivAt_real {p q r s : ℝ} (h : p * s - q * r = 1) {z : ℂ} (hz : (r : ℂ) * z + s ≠ 0) :
    HasDerivAt (M p q r s) (((r : ℂ) * z + s) ^ 2)⁻¹ z := by
  have hC : (p : ℂ) * s - q * r = 1 := by exact_mod_cast h
  have h1 : HasDerivAt (fun z : ℂ => (p : ℂ) * z + q) p z := by simpa using ((hasDerivAt_id z).const_mul (p : ℂ)).add_const (q : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => (r : ℂ) * z + s) r z := by simpa using ((hasDerivAt_id z).const_mul (r : ℂ)).add_const (s : ℂ)
  have e : ((p : ℂ) * ((r : ℂ) * z + s) - ((p : ℂ) * z + q) * r) / ((r : ℂ) * z + s) ^ 2 = (((r : ℂ) * z + s) ^ 2)⁻¹ := by
    rw [div_eq_iff (pow_ne_zero 2 hz), inv_mul_cancel₀ (pow_ne_zero 2 hz)]
    linear_combination hC
  rw [← e]
  exact h1.div h2 hz

/-- The inverse of a real Möbius map on the upper half-plane. -/
theorem real_inverse {p q r s : ℝ} (h : p * s - q * r = 1) {w : ℂ} (hw : 0 < w.im) : M p q r s (M s (-q) (-r) p w) = w := by
  have h' : s * p - -q * -r = 1 := by linarith
  have d1 := den_ne h' hw
  have i1 : 0 < (M s (-q) (-r) p w).im := by rw [real_im h']; exact div_pos hw (normSq_pos.mpr d1)
  have d2 := den_ne h i1
  have e : M s (-q) (-r) p w * (((-r : ℝ) : ℂ) * w + p) = s * w + ((-q : ℝ) : ℂ) := div_mul_cancel₀ _ d1
  rw [BoundaryAgreement.real, div_eq_iff d2]
  apply mul_right_cancel₀ d1
  simp only [ofReal_neg] at e ⊢
  linear_combination ((p : ℂ) - w * r) * e

/-- The coefficient of a lift, extended by zero. -/
def coeff (U : ℍ ≃ₜ ℍ) (z : ℂ) : ℂ :=
  if 0 < z.im then antiPart (fderiv ℝ (upperExpression U) z) / linearPart (fderiv ℝ (upperExpression U) z) else 0

/-- The coefficient of a lift that conjugates `γ` to a real Möbius map is invariant under `γ`. -/
theorem coeff_invariant {U : ℍ ≃ₜ ℍ} {γ δ : ℍ ≃ᵢ ℍ} (hU : ∀ z, δ (U z) = U (γ z)) {p q r s p' q' r' s' : ℝ} (h : p * s - q * r = 1)
    (h' : p' * s' - q' * r' = 1) (hγ : ∀ z : ℍ, ((γ z : ℍ) : ℂ) = M p q r s z) (hδ : ∀ z : ℍ, ((δ z : ℍ) : ℂ) = M p' q' r' s' z)
    {z : ℂ} (hd : 0 < z.im → DifferentiableAt ℝ (upperExpression U) z) :
    coeff U (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = coeff U z * conj ((r : ℂ) * z + s) ^ 2 := by
  by_cases hz : 0 < z.im
  swap
  · have : ¬ 0 < (M p q r s z).im := by
      rw [real_im h, not_lt]
      exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (normSq_nonneg _)
    rw [coeff, coeff, if_neg this, if_neg hz, zero_mul, zero_mul]
  let Z : ℍ := ⟨z, hz⟩
  have dz := den_ne h hz
  set u := (r : ℂ) * z + s with hu
  have hwim : 0 < (M p q r s z).im := by rw [← hγ Z]; exact (γ Z).im_pos
  set w := M p q r s z with hw
  have hn : s * p - -q * -r = 1 := by linarith
  have hC : (p : ℂ) * s - q * r = 1 := by exact_mod_cast h
  have hNw : M s (-q) (-r) p w = z := by
    have := real_inverse hn hz
    simpa only [neg_neg] using this
  have hden : ((-r : ℝ) : ℂ) * w + p = u⁻¹ := by
    have e : w * u = p * z + q := div_mul_cancel₀ _ dz
    apply eq_inv_of_mul_eq_one_left
    rw [ofReal_neg]
    linear_combination -(r : ℂ) * e + (p : ℂ) * hu + hC
  have hN : HasDerivAt (M s (-q) (-r) p) (u ^ 2) w := by
    have := hasDerivAt_real hn (z := w) (by rw [hden]; exact inv_ne_zero dz)
    rwa [hden, inv_pow, inv_inv] at this
  have hEz : 0 < (upperExpression U z).im := by
    have := upperExpression_apply U Z
    rw [this]; exact (U Z).im_pos
  have hk := den_ne h' hEz
  have hD := hasDerivAt_real h' (z := upperExpression U z) hk
  set k := ((r' : ℂ) * upperExpression U z + s') ^ 2 with hkdef
  have hk0 : k ≠ 0 := pow_ne_zero 2 hk
  let L := fderiv ℝ (upperExpression U) z
  have hUpper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hE : upperExpression U =ᶠ[𝓝 w] (M p' q' r' s') ∘ upperExpression U ∘ (M s (-q) (-r) p) := by
    filter_upwards [hUpper.mem_nhds hwim] with y hy
    have hi : 0 < (M s (-q) (-r) p y).im := by rw [real_im hn]; exact div_pos hy (normSq_pos.mpr (den_ne hn hy))
    let Y : ℍ := ⟨M s (-q) (-r) p y, hi⟩
    have e1 : γ Y = ⟨y, hy⟩ := UpperHalfPlane.ext ((hγ Y).trans (real_inverse h hy))
    have e2 := upperExpression_apply U Y
    have e3 := upperExpression_apply U (⟨y, hy⟩ : ℍ)
    change upperExpression U y = M p' q' r' s' (upperExpression U (Y : ℂ))
    rw [e2, ← hδ, hU, e1]
    exact e3
  have hcomp : HasFDerivAt (upperExpression U) (((ContinuousLinearMap.toSpanSingleton ℂ k⁻¹).restrictScalars ℝ).comp
      (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ (u ^ 2)).restrictScalars ℝ))) w := by
    have hL : HasFDerivAt (upperExpression U) L (M s (-q) (-r) p w) := by rw [hNw]; exact (hd hz).hasFDerivAt
    have hD' : HasFDerivAt (M p' q' r' s') ((ContinuousLinearMap.toSpanSingleton ℂ k⁻¹).restrictScalars ℝ) ((upperExpression U ∘ M s (-q) (-r) p) w) := by
      rw [Function.comp_apply, hNw]; exact hD.hasFDerivAt.restrictScalars ℝ
    exact (hD'.comp w (hL.comp w (hN.hasFDerivAt.restrictScalars ℝ))).congr_of_eventuallyEq hE
  have hv (v : ℂ) : fderiv ℝ (upperExpression U) w v = k⁻¹ * (linearPart L * (u ^ 2 * v) + antiPart L * conj (u ^ 2 * v)) := by
    rw [hcomp.fderiv, ← decomposition]
    simp [mul_comm]
  have e1 : linearPart (fderiv ℝ (upperExpression U) w) = k⁻¹ * u ^ 2 * linearPart L := by
    rw [linearPart, hv, hv]
    simp only [mul_one, map_mul, conj_I]
    linear_combination (-(k⁻¹ * linearPart L * u ^ 2) / 2 + k⁻¹ * antiPart L * conj (u ^ 2) / 2) * I_sq
  have e2 : antiPart (fderiv ℝ (upperExpression U) w) = k⁻¹ * conj u ^ 2 * antiPart L := by
    rw [antiPart, hv, hv]
    simp only [mul_one, map_mul, conj_I, map_pow]
    linear_combination (k⁻¹ * linearPart L * u ^ 2 / 2 - k⁻¹ * antiPart L * conj u ^ 2 / 2) * I_sq
  rw [coeff, coeff, if_pos hwim, if_pos hz, e1, e2]
  change _ = antiPart L / linearPart L * conj u ^ 2
  by_cases hl : linearPart L = 0
  · simp [hl]
  · field_simp

/-- Truncation by the coefficient modulus preserves deck covariance. -/
theorem clip_covariant {β β' d : ℂ} (hEq : β' * d ^ 2 = β * conj d ^ 2) (t : ℝ) :
    (if ‖β'‖ ≤ t then β' else 0) * d ^ 2 = (if ‖β‖ ≤ t then β else 0) * conj d ^ 2 := by
  by_cases hd : d = 0
  · simp [hd]
  have hNorm := congrArg norm hEq
  simp only [norm_mul, norm_pow, Complex.norm_conj] at hNorm
  have h := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)) hNorm
  by_cases hSmall : ‖β‖ ≤ t
  · simpa only [h, if_pos hSmall] using hEq
  · simp only [h, if_neg hSmall, zero_mul]

end Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance

#print axioms Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance.hasDerivAt_real
#print axioms Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance.real_inverse
#print axioms Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance.coeff_invariant
#print axioms Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance.clip_covariant
