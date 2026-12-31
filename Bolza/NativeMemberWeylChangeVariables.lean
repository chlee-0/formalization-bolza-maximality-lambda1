/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPNativeBeltramiDifferential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberWeylChangeVariables

open Complex Filter MeasureTheory Set WPNativeBeltramiDifferential
open scoped ComplexConjugate ContDiff

/-- The Jacobian-weighted antiholomorphic derivative of a test function
in the new coordinates, expressed through the pulled-back test. -/
private theorem test_wirtinger_pullback (P T : ℂ →L[ℝ] ℂ) :
    (realDet P : ℂ) * antiPart T =
      linearPart P * antiPart (T.comp P) - antiPart P * linearPart (T.comp P) := by
  have h := coefficients_unique (T.comp P)
    (linearPart T * linearPart P + antiPart T * conj (antiPart P))
    (linearPart T * antiPart P + antiPart T * conj (linearPart P)) (fun v => by
      rw [ContinuousLinearMap.comp_apply, decomposition T (P v), decomposition P v,
        map_add, map_mul, map_mul, Complex.conj_conj]
      ring)
  rw [determinant P, Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self, h.1, h.2]
  ring

/-- Change variables in the complex weak test integral using the actual
positive Jacobian of the chart. -/
private theorem weak_test_change_variables (ψ : OpenPartialHomeomorph ℂ ℂ) (f φ : ℂ → ℂ)
    (hψ : ∀ z ∈ ψ.source, DifferentiableAt ℝ ψ z)
    (hφ : ∀ w ∈ ψ.target, DifferentiableAt ℝ φ w)
    (hJ : ∀ z ∈ ψ.source, 0 < realDet (fderiv ℝ ψ z)) :
    (∫ w in ψ.target, f (ψ.symm w) * antiPart (fderiv ℝ φ w)) =
      ∫ z in ψ.source, f z *
        (linearPart (fderiv ℝ ψ z) * antiPart (fderiv ℝ (φ ∘ ψ) z) -
          antiPart (fderiv ℝ ψ z) * linearPart (fderiv ℝ (φ ∘ ψ) z)) := by
  have h := integral_target_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    (f := ψ) (fun z hz => (hψ z hz).hasFDerivAt)
    (fun w => f (ψ.symm w) * antiPart (fderiv ℝ φ w))
  refine h.trans (setIntegral_congr_fun ψ.open_source.measurableSet ?_)
  intro z hz
  change |realDet (fderiv ℝ ψ z)| • (f (ψ.symm (ψ z)) * antiPart (fderiv ℝ φ (ψ z))) =
    f z * (linearPart (fderiv ℝ ψ z) * antiPart (fderiv ℝ (φ ∘ ψ) z) -
      antiPart (fderiv ℝ ψ z) * linearPart (fderiv ℝ (φ ∘ ψ) z))
  rw [abs_of_pos (hJ z hz), ψ.left_inv hz, Complex.real_smul,
    fderiv_comp z (hφ (ψ z) (ψ.map_source hz)) (hψ z hz), ← test_wirtinger_pullback]
  ring

/-- The two compactly supported test products differ by the mixed chart
term and the pulled-back derivatives of the original test. -/
private theorem weak_test_product_rule (a b χ : ℂ → ℂ) (z : ℂ)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hχ : DifferentiableAt ℝ χ z) :
    antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z) =
      a z * antiPart (fderiv ℝ χ z) - b z * linearPart (fderiv ℝ χ z) +
        χ z * (antiPart (fderiv ℝ a z) - linearPart (fderiv ℝ b z)) := by
  rw [fderiv_mul ha hχ, fderiv_mul hb hχ]
  simp only [antiPart, linearPart, IsAddApply.add_apply,
    IsSMulApply.smul_apply, smul_eq_mul]
  ring

/-- The derivatives of the two chart coefficients give the same mixed
Wirtinger derivative. This is the cancellation in the test product rule. -/
private theorem chart_mixed_wirtinger (ψ : ℂ → ℂ) (z : ℂ) (hψ : ContDiffAt ℝ 2 ψ z) :
    antiPart (fderiv ℝ (fun w => linearPart (fderiv ℝ ψ w)) z) =
      linearPart (fderiv ℝ (fun w => antiPart (fderiv ℝ ψ w)) z) := by
  let H := fderiv ℝ (fderiv ℝ ψ) z
  have hD := (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hEval (v : ℂ) : HasFDerivAt (fun w => fderiv ℝ ψ w v) (H.flip v) z := by
    simpa only [H, ContinuousLinearMap.comp_zero, zero_add] using
      hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hA := (((hEval 1).sub ((hEval I).const_mul I)).const_mul ((2 : ℂ)⁻¹)).fderiv
  have hB := (((hEval 1).add ((hEval I).const_mul I)).const_mul ((2 : ℂ)⁻¹)).fderiv
  have hSwap : H I 1 = H 1 I := (hψ.isSymmSndFDerivAt (by norm_num)).eq I 1
  have hDiv (w : ℂ) : w / 2 = (2 : ℂ)⁻¹ * w := by rw [div_eq_mul_inv, mul_comm]
  have hAeq : (fun w => linearPart (fderiv ℝ ψ w)) =
      (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ ψ w 1 - I * fderiv ℝ ψ w I)) :=
    funext (fun _ => hDiv _)
  have hBeq : (fun w => antiPart (fderiv ℝ ψ w)) =
      (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ ψ w 1 + I * fderiv ℝ ψ w I)) :=
    funext (fun _ => hDiv _)
  have hA' : fderiv ℝ (fun w => linearPart (fderiv ℝ ψ w)) z =
      (2 : ℂ)⁻¹ • (H.flip 1 - I • H.flip I) := by
    rw [hAeq]
    exact hA
  have hB' : fderiv ℝ (fun w => antiPart (fderiv ℝ ψ w)) z =
      (2 : ℂ)⁻¹ • (H.flip 1 + I • H.flip I) := by
    rw [hBeq]
    exact hB
  rw [hA', hB']
  simp only [antiPart, linearPart, IsSubApply.sub_apply,
    IsAddApply.add_apply, IsSMulApply.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hSwap]
  ring

set_option maxHeartbeats 1000000 in
/-- The source weak integration-by-parts identity implies the target
weak Cauchy–Riemann test when both maps have the same coefficient. -/
theorem weak_test_zero (ψ : OpenPartialHomeomorph ℂ ℂ) (f φ μ fz fbar : ℂ → ℂ)
    (hψ : ∀ z ∈ ψ.source, ContDiffAt ℝ 2 ψ z)
    (hφ : ∀ w ∈ ψ.target, DifferentiableAt ℝ φ w)
    (hJ : ∀ z ∈ ψ.source, 0 < realDet (fderiv ℝ ψ z))
    (hChart : ∀ z ∈ ψ.source, antiPart (fderiv ℝ ψ z) = μ z * linearPart (fderiv ℝ ψ z))
    (hWeak : ∀ᵐ z ∂(volume.restrict ψ.source), fbar z = μ z * fz z)
    (hIBP :
      let a := fun z => linearPart (fderiv ℝ ψ z)
      let b := fun z => antiPart (fderiv ℝ ψ z)
      let χ := φ ∘ ψ
      (∫ z in ψ.source, f z *
        (antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z))) =
        -(∫ z in ψ.source, χ z * (a z * fbar z - b z * fz z))) :
    (∫ w in ψ.target, f (ψ.symm w) * antiPart (fderiv ℝ φ w)) = 0 := by
  let a := fun z => linearPart (fderiv ℝ ψ z)
  let b := fun z => antiPart (fderiv ℝ ψ z)
  let χ := φ ∘ ψ
  have hDiff (z : ℂ) (hz : z ∈ ψ.source) : DifferentiableAt ℝ ψ z :=
    (hψ z hz).differentiableAt (by norm_num)
  rw [weak_test_change_variables ψ f φ hDiff hφ hJ]
  change (∫ z in ψ.source, f z * (a z * antiPart (fderiv ℝ χ z) -
    b z * linearPart (fderiv ℝ χ z))) = 0
  calc
    _ = ∫ z in ψ.source, f z * (antiPart (fderiv ℝ (a * χ) z) -
        linearPart (fderiv ℝ (b * χ) z)) := by
      apply setIntegral_congr_fun ψ.open_source.measurableSet
      intro z hz
      have hD := ((hψ z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hEval (v : ℂ) := hD.clm_apply (differentiableAt_const v)
      have ha : DifferentiableAt ℝ a z := by
        change DifferentiableAt ℝ (fun w => (fderiv ℝ ψ w 1 - I * fderiv ℝ ψ w I) / 2) z
        have hNumerator := (hEval 1).sub ((hEval I).const_mul I)
        have hScaled := hNumerator.const_mul ((2 : ℂ)⁻¹)
        change DifferentiableAt ℝ
          (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ ψ w 1 - I * fderiv ℝ ψ w I)) z at hScaled
        simpa only [div_eq_inv_mul] using hScaled
      have hb : DifferentiableAt ℝ b z := by
        change DifferentiableAt ℝ (fun w => (fderiv ℝ ψ w 1 + I * fderiv ℝ ψ w I) / 2) z
        have hNumerator := (hEval 1).add ((hEval I).const_mul I)
        have hScaled := hNumerator.const_mul ((2 : ℂ)⁻¹)
        change DifferentiableAt ℝ
          (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ ψ w 1 + I * fderiv ℝ ψ w I)) z at hScaled
        simpa only [div_eq_inv_mul] using hScaled
      have hχ := (hφ (ψ z) (ψ.map_source hz)).comp z (hDiff z hz)
      change f z * (a z * antiPart (fderiv ℝ χ z) - b z * linearPart (fderiv ℝ χ z)) =
        f z * (antiPart (fderiv ℝ (a * χ) z) - linearPart (fderiv ℝ (b * χ) z))
      rw [weak_test_product_rule a b χ z ha hb hχ]
      rw [show antiPart (fderiv ℝ a z) = linearPart (fderiv ℝ b z) from
        chart_mixed_wirtinger ψ z (hψ z hz), sub_self, mul_zero, add_zero]
    _ = -(∫ z in ψ.source, χ z * (a z * fbar z - b z * fz z)) := hIBP
    _ = 0 := by
      have hZero : (∫ z in ψ.source, χ z * (a z * fbar z - b z * fz z)) = 0 := by
        calc
          _ = ∫ _ in ψ.source, (0 : ℂ) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem ψ.open_source.measurableSet, hWeak] with z hz hEq
            change χ z * (a z * fbar z - antiPart (fderiv ℝ ψ z) * fz z) = 0
            rw [hEq, hChart z hz]
            change χ z * (a z * (μ z * fz z) - (μ z * a z) * fz z) = 0
            ring
          _ = 0 := integral_zero _ _
      rw [hZero, neg_zero]

end Bolza.NativeMemberWeylChangeVariables
