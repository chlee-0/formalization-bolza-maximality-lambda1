/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.T3NativeWPUnits

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.LocalMaxChartNorm

open MeasureTheory WPNativeBolzaEvaluation
open scoped BigOperators

/-- The two real triples used by the normalized native member. -/
abbrev Coefficients := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- The manuscript WP norm, computed on the
independently defined native volume of SAME G. -/
def harmonicNorm (G : Geometry) (F : WPNativeBeltramiComplex.fields G.rho) : ℝ :=
  Real.sqrt (WPNativeBeltramiField.wpNormSq F.val G.metric
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric))

/-- The WP norm of a raw complex source coefficient vector. The scalar is the
same exact positive scalar as in T3NativeWPGram.six_gram_scalar. -/
theorem raw_norm (G : Geometry) (z : Fin 3 → ℂ) :
    harmonicNorm G (T3QuadraticDictionary.field G z) =
      Real.sqrt (T3NativeWPUnits.weight G * ∑ n : Fin 3, ‖z n‖ ^ 2) := by
  rw [harmonicNorm, T3NativeWPUnits.wpNormSq_formula]

def wpNorm (G : Geometry) (c : Coefficients) : ℝ :=
  harmonicNorm G (T3QuadraticDictionary.field G
    (T3NativeWPUnits.normalizedDirection G c.1 c.2))

/-- The DT sign changes and division by sqrt(weight G) give the exact Euclidean
six-real norm for these normalized coordinates. -/
theorem wpNorm_formula (G : Geometry) (c : Coefficients) :
    wpNorm G c = Real.sqrt (∑ n : Fin 3, (c.1 n ^ 2 + c.2 n ^ 2)) := by
  rw [wpNorm, harmonicNorm, T3NativeWPUnits.normalized_wpNormSq]

theorem wpNorm_continuous (G : Geometry) : Continuous (wpNorm G) := by
  change Continuous (fun c : Coefficients => wpNorm G c)
  simp only [wpNorm_formula]
  fun_prop

theorem coordinate_norm_le (G : Geometry) (c : Coefficients) : ‖c‖ ≤ wpNorm G c := by
  have hnonneg : 0 ≤ wpNorm G c := Real.sqrt_nonneg _
  have hsum : 0 ≤ ∑ n : Fin 3, (c.1 n ^ 2 + c.2 n ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hs : wpNorm G c ^ 2 = ∑ n : Fin 3, (c.1 n ^ 2 + c.2 n ^ 2) := by
    rw [wpNorm_formula, Real.sq_sqrt hsum]
  have hterm (i : Fin 3) :
      c.1 i ^ 2 + c.2 i ^ 2 ≤ ∑ n : Fin 3, (c.1 n ^ 2 + c.2 n ^ 2) :=
    Finset.single_le_sum (f := fun n : Fin 3 => c.1 n ^ 2 + c.2 n ^ 2)
      (fun n _ => add_nonneg (sq_nonneg (c.1 n)) (sq_nonneg (c.2 n))) (Finset.mem_univ i)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hnonneg,
    pi_norm_le_iff_of_nonneg hnonneg]
  constructor <;> intro i
  all_goals
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hnonneg, sq_abs, hs]
    linarith [hterm i, sq_nonneg (c.1 i), sq_nonneg (c.2 i)]

end Bolza.LocalMaxChartNorm
