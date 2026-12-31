/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierPolarDeriv

open Complex InnerProductSpace Laplacian

theorem second_deriv_eq {F : ℝ → ℂ} {t : ℝ} (hF : ContDiffAt ℝ 2 F t) :
    deriv (deriv F) t = fderiv ℝ (fderiv ℝ F) t 1 1 := by
  exact (hF.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).hasDerivAt.deriv

theorem second_deriv_comp {F : ℂ → ℂ} {γ : ℝ → ℂ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hF : ContDiffAt ℝ 2 F (γ t)) :
    deriv (deriv (F ∘ γ)) t =
      fderiv ℝ (fderiv ℝ F) (γ t) (deriv γ t) (deriv γ t) +
        fderiv ℝ F (γ t) (deriv (deriv γ) t) := by
  rw [second_deriv_eq (hF.comp t hγ), TauCeti.fderiv_fderiv_comp_apply hF hγ,
    ← second_deriv_eq hγ]
  rfl

theorem ray_contDiff (θ : ℝ) : ContDiff ℝ 2 (fun t : ℝ => circleMap 0 t θ) := by
  simp only [circleMap_zero]
  exact Complex.ofRealCLM.contDiff.mul contDiff_const

theorem radial_first {F : ℂ → ℂ} {t θ : ℝ}
    (hF : ContDiffAt ℝ 2 F (circleMap 0 t θ)) :
    deriv (fun s => F (circleMap 0 s θ)) t =
      fderiv ℝ F (circleMap 0 t θ) (exp (θ * I)) :=
  ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (TauCeti.hasDerivAt_circleMap_radius 0 t θ)).deriv

/-- The planar Laplacian in polar coordinates, with the angular term on the left. -/
theorem polar_laplacian {F : ℂ → ℂ} {t θ : ℝ} (ht : 0 < t)
    (hF : ContDiffAt ℝ 2 F (circleMap 0 t θ)) :
    deriv (deriv fun s => F (circleMap 0 s θ)) t +
      t⁻¹ • deriv (fun s => F (circleMap 0 s θ)) t +
      (t ^ 2)⁻¹ • deriv (deriv (F ∘ circleMap 0 t)) θ = Δ F (circleMap 0 t θ) := by
  let e := exp (θ * I)
  let w := circleMap 0 t θ
  let D := fderiv ℝ F w
  let H := fderiv ℝ (fderiv ℝ F) w
  have hw : w = t • e := by simp [w, e, circleMap_zero, Complex.real_smul]
  have ha : deriv (circleMap 0 t) θ = t • (I * e) := by
    calc
      deriv (circleMap 0 t) θ = w * I := deriv_circleMap 0 t θ
      _ = t • (I * e) := by rw [hw]; simp only [Complex.real_smul]; ring
  have hr : deriv (fun s => circleMap 0 s θ) = fun _ => e :=
    funext fun s => (TauCeti.hasDerivAt_circleMap_radius 0 s θ).deriv
  have hsecond := second_deriv_comp (ray_contDiff θ).contDiffAt hF
  rw [hr, deriv_const, map_zero, add_zero] at hsecond
  have hang := second_deriv_comp (contDiff_circleMap 0 t).contDiffAt hF
  rw [ha, TauCeti.deriv_deriv_circleMap] at hang
  change deriv (deriv (F ∘ circleMap 0 t)) θ =
    H (t • (I * e)) (t • (I * e)) + D (-w) at hang
  change deriv (deriv fun s => F (circleMap 0 s θ)) t = H e e at hsecond
  have ht₂ : (t ^ 2)⁻¹ * t * t = 1 := by field_simp [ht.ne']
  have he : ‖e‖ = 1 := by
    simpa only [TauCeti.circleMap_zero_one, abs_one] using norm_circleMap_zero (1 : ℝ) θ
  have hs := H.apply_add_apply_I_mul_eq_norm_sq_smul
    ((hF.isSymmSndFDerivAt (by norm_num)).eq 1 I) e
  change H e e + H (I * e) (I * e) = ‖e‖ ^ 2 • (H 1 1 + H I I) at hs
  have htrace : H e e + H (I * e) (I * e) = Δ F w := by
    rw [he, one_pow, one_smul] at hs
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simpa only [H, iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using hs
  change deriv (deriv fun s => F (circleMap 0 s θ)) t + t⁻¹ • deriv (fun s => F (circleMap 0 s θ)) t +
    (t ^ 2)⁻¹ • deriv (deriv (F ∘ circleMap 0 t)) θ = Δ F w
  rw [hsecond, radial_first hF, hang, ← htrace]
  change H e e + t⁻¹ • D e + (t ^ 2)⁻¹ •
    (H (t • (I * e)) (t • (I * e)) + D (-w)) = H e e + H (I * e) (I * e)
  rw [hw]
  simp only [map_smul, IsSMulApply.smul_apply, map_neg, smul_add, smul_neg,
    smul_smul]
  have hcancel : (t ^ 2)⁻¹ * t = t⁻¹ := by field_simp [ht.ne']
  have hunit : (t ^ 2)⁻¹ * (t * t) = 1 := by simpa only [mul_assoc] using ht₂
  rw [hunit, hcancel, one_smul]
  abel

end Bolza.SpectralTrace.EigenfunctionMultiplierPolarDeriv
