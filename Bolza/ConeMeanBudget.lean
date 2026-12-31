/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ConeAssembly
public import Bolza.T3Corrector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Mean bounds in the production direction coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ConeMeanBudget

open ConePatternBounds
open scoped BigOperators

/-- The production directions must be converted back to the coefficient
coordinates when evaluating the signed record pattern. -/
def productionVector (h : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  meanVector h (T3Corrector.DT x) (T3Corrector.DT y)

theorem sqNorm_DT (x : Fin 3 → ℝ) : sqNorm (T3Corrector.DT x) = sqNorm x := by
  simp [sqNorm, Fin.sum_univ_three, T3Corrector.DT, T3Corrector.dt] <;> ring

/-- Transport the trial and coefficient scales to the production directions.
The formula holds at zero size as well. -/
theorem normalized_pattern (a t w h : ℝ) (u v : Fin 3 → ℝ) :
    (fun i => a * (t ^ 2 / w) * meanVector h u v i) =
      productionVector (a * h / w) (t • T3Corrector.DT u) (t • T3Corrector.DT v) := by
  unfold productionVector
  simp only [map_smul, T3Corrector.DT_involution]
  funext i
  fin_cases i <;>
    simp [meanVector, cross, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv] <;> ring

/-- The production sign transport preserves the mean cap. -/
theorem production_norm_bound (h t : ℝ) (x y : Fin 3 → ℝ)
    (ht : t ^ 2 = sqNorm x + sqNorm y) :
    √(sqNorm (productionVector h x y)) ≤ |h| * t ^ 2 / 2 := by
  simpa only [productionVector, sqNorm_DT, ← ht] using
    meanVector_norm_bound h (T3Corrector.DT x) (T3Corrector.DT y)

/-- After transport, the error in the mean vector is bounded by half the
scalar coefficient error times the squared size. -/
theorem transported_residual_bound (h href δ t : ℝ) (x y : Fin 3 → ℝ)
    (hδ : |h - href| ≤ δ) (ht : t ^ 2 = sqNorm x + sqNorm y) :
    √(sqNorm (fun i => productionVector h x y i - productionVector href x y i)) ≤
      δ * t ^ 2 / 2 := by
  have hsub : (fun i => productionVector h x y i - productionVector href x y i) =
      productionVector (h - href) x y := by
    funext i
    fin_cases i <;> simp [productionVector, meanVector] <;> ring
  rw [hsub]
  exact (production_norm_bound (h - href) t x y ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (sq_nonneg t)) (by norm_num))

/-- An absolute raw mean bound and the existing alignment loss give the
absolute mean premise of the cone deficit for a unit column. -/
theorem aligned_mean_bound (B v : Fin 3 → ℝ) (m loss β t : ℝ) (hv : sqNorm v = 1)
    (hAlign : |m - dot B v| ≤ loss)
    (hBudget : √(sqNorm B) + loss ≤ β * t ^ 2) :
    |m| ≤ β * t ^ 2 := by
  have hB : 0 ≤ sqNorm B := Finset.sum_nonneg fun i _ => sq_nonneg (B i)
  have hDot : |dot B v| ≤ √(sqNorm B) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hB]
    have hCauchy : dot B v ^ 2 ≤ sqNorm B * sqNorm v :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simpa only [hv, mul_one] using hCauchy
  have hTri : |m| ≤ |m - dot B v| + |dot B v| := by
    simpa only [sub_add_cancel] using abs_add_le (m - dot B v) (dot B v)
  linarith only [hDot, hTri, hAlign, hBudget]

end Bolza.ConeMeanBudget

#print axioms Bolza.ConeMeanBudget.productionVector
#print axioms Bolza.ConeMeanBudget.sqNorm_DT
#print axioms Bolza.ConeMeanBudget.normalized_pattern
#print axioms Bolza.ConeMeanBudget.production_norm_bound
#print axioms Bolza.ConeMeanBudget.transported_residual_bound
#print axioms Bolza.ConeMeanBudget.aligned_mean_bound
