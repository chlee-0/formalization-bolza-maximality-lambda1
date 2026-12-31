/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.BetaPointwise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Integration of the two KY squares, with the permutation moments explicit. -/

@[expose] public section

namespace Bolza.KYBall.BetaIntegral

open MeasureTheory
open BetaPointwise

variable {X : Type*} {E : X → Type*}
  [MeasurableSpace X] [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

noncomputable def weightedSquare (S : X → ℝ) (n : X → Fin 3 → ℝ)
    (T : (x : X) → Fin 3 → E x) (i j : Fin 3) (x : X) : ℝ :=
  S x * squareTerm (n x) (T x) i j

noncomputable def weightedCross (S : X → ℝ) (n : X → Fin 3 → ℝ)
    (T : (x : X) → Fin 3 → E x) (i j : Fin 3) (x : X) : ℝ :=
  S x * crossTerm (n x) (T x) i j

noncomputable def mass (μ : Measure X) (S : X → ℝ)
    (T : (x : X) → Fin 3 → E x) : ℝ :=
  ∫ x, S x * ‖T x 0‖ ^ 2 ∂μ

noncomputable def beta (μ : Measure X) (S : X → ℝ) (n : X → Fin 3 → ℝ)
    (T : (x : X) → Fin 3 → E x) : ℝ :=
  -(∫ x, weightedCross S n T 0 1 x ∂μ)

/-- The three moment equalities supplied by simultaneous permutation of the
indices in the source. -/
structure PermutationMoments (μ : Measure X) (S : X → ℝ) (n : X → Fin 3 → ℝ)
    (T : (x : X) → Fin 3 → E x) : Prop where
  diagonal : ∀ i, (∫ x, weightedSquare S n T i i x ∂μ) =
    (∫ x, weightedSquare S n T 0 0 x ∂μ)
  offDiagonal : ∀ i j, i ≠ j → (∫ x, weightedSquare S n T i j x ∂μ) =
    (∫ x, weightedSquare S n T 0 1 x ∂μ)
  cross : ∀ i j, i ≠ j → (∫ x, weightedCross S n T i j x ∂μ) =
    (∫ x, weightedCross S n T 0 1 x ∂μ)

variable {μ : Measure X} {S : X → ℝ} {n : X → Fin 3 → ℝ} {T : (x : X) → Fin 3 → E x}

private theorem integral_three {f g h : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, f x + g x + h x ∂μ) =
      (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hadd := integral_add (hf.add hg) hh
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add hf hg]

private theorem mass_eq_moments (hn : ∀ᵐ x ∂μ, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    (hA : ∀ i j, Integrable (weightedSquare S n T i j) μ)
    (hperm : PermutationMoments μ S n T) :
    mass μ S T = 2 * (∫ x, weightedSquare S n T 0 1 x ∂μ) +
      (∫ x, weightedSquare S n T 0 0 x ∂μ) := by
  calc
    mass μ S T = ∫ x, weightedSquare S n T 0 0 x +
        weightedSquare S n T 1 0 x + weightedSquare S n T 2 0 x ∂μ := by
      unfold mass
      apply integral_congr_ae
      filter_upwards [hn] with x hx
      simp only [weightedSquare, squareTerm]
      calc
        S x * ‖T x 0‖ ^ 2 = S x * ‖T x 0‖ ^ 2 * (n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2) := by
          rw [hx, mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [integral_three (hA 0 0) (hA 1 0) (hA 2 0),
        hperm.offDiagonal 1 0 (by decide +kernel),
        hperm.offDiagonal 2 0 (by decide +kernel)]
      ring

/-- The integrated minus-square identity in KY. -/
theorem mass_add_two_beta (hn : ∀ᵐ x ∂μ, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    (hA : ∀ i j, Integrable (weightedSquare S n T i j) μ)
    (hB : ∀ i j, Integrable (weightedCross S n T i j) μ)
    (hperm : PermutationMoments μ S n T) :
    mass μ S T + 2 * beta μ S n T =
      ∫ x, S x * (‖n x 0 • T x 1 - n x 1 • T x 0‖ ^ 2 + ‖n x 0 • T x 0‖ ^ 2) ∂μ := by
  symm
  calc
    _ = ∫ x, weightedSquare S n T 0 1 x + weightedSquare S n T 1 0 x +
        weightedSquare S n T 0 0 x - 2 * weightedCross S n T 0 1 x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [sub_square (n x) (T x)]
        simp only [weightedSquare, weightedCross]
        ring
    _ = _ := by
      have hsub := integral_sub (((hA 0 1).add (hA 1 0)).add (hA 0 0))
        ((hB 0 1).const_mul 2)
      simp only [Pi.add_apply] at hsub
      rw [hsub, integral_three (hA 0 1) (hA 1 0) (hA 0 0), integral_const_mul,
        hperm.offDiagonal 1 0 (by decide +kernel), mass_eq_moments hn hA hperm, beta]
      ring

private theorem integral_plus_expansion
    (hA : ∀ i j, Integrable (weightedSquare S n T i j) μ)
    (hB : ∀ i j, Integrable (weightedCross S n T i j) μ)
    (hperm : PermutationMoments μ S n T) :
    (∫ x, (weightedSquare S n T 0 1 x + weightedSquare S n T 1 0 x +
        (1 / 3 : ℝ) * (weightedSquare S n T 0 0 x + weightedSquare S n T 1 1 x +
          weightedSquare S n T 2 2 x)) +
      (2 * weightedCross S n T 0 1 x +
        (2 / 3 : ℝ) * (weightedCross S n T 0 1 x + weightedCross S n T 0 2 x +
          weightedCross S n T 1 2 x)) ∂μ) =
      2 * (∫ x, weightedSquare S n T 0 1 x ∂μ) +
        (∫ x, weightedSquare S n T 0 0 x ∂μ) + 4 * (∫ x, weightedCross S n T 0 1 x ∂μ) := by
  have hdiag := (((hA 0 0).add (hA 1 1)).add (hA 2 2)).const_mul (1 / 3 : ℝ)
  have hoff := (hA 0 1).add (hA 1 0)
  have hcross := (((hB 0 1).add (hB 0 2)).add (hB 1 2)).const_mul (2 / 3 : ℝ)
  have href := (hB 0 1).const_mul 2
  have hadd := integral_add (hoff.add hdiag) (href.add hcross)
  have hAddSquare := integral_add hoff hdiag
  have hAddOff := integral_add (hA 0 1) (hA 1 0)
  have hAddCross := integral_add href hcross
  simp only [Pi.add_apply] at hadd hAddSquare hAddCross
  rw [hadd, hAddSquare, hAddOff, hAddCross]
  simp only [integral_const_mul, integral_three (hA 0 0) (hA 1 1) (hA 2 2),
    integral_three (hB 0 1) (hB 0 2) (hB 1 2),
    hperm.diagonal 1, hperm.diagonal 2, hperm.offDiagonal 1 0 (by decide +kernel),
    hperm.cross 0 2 (by decide +kernel), hperm.cross 1 2 (by decide +kernel)]
  ring

/-- The integrated plus-square identity in KY. -/
theorem mass_sub_four_beta (hn : ∀ᵐ x ∂μ, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    (hA : ∀ i j, Integrable (weightedSquare S n T i j) μ)
    (hB : ∀ i j, Integrable (weightedCross S n T i j) μ)
    (hperm : PermutationMoments μ S n T) :
    mass μ S T - 4 * beta μ S n T =
      ∫ x, S x * (‖n x 0 • T x 1 + n x 1 • T x 0‖ ^ 2 +
        (1 / 3 : ℝ) * ‖n x 0 • T x 0 + n x 1 • T x 1 + n x 2 • T x 2‖ ^ 2) ∂μ := by
  symm
  calc
    _ = ∫ x, (weightedSquare S n T 0 1 x + weightedSquare S n T 1 0 x +
        (1 / 3 : ℝ) * (weightedSquare S n T 0 0 x + weightedSquare S n T 1 1 x +
          weightedSquare S n T 2 2 x)) +
      (2 * weightedCross S n T 0 1 x +
        (2 / 3 : ℝ) * (weightedCross S n T 0 1 x + weightedCross S n T 0 2 x +
          weightedCross S n T 1 2 x)) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [plus_square (n x) (T x)]
        simp only [weightedSquare, weightedCross]
        ring
    _ = _ := by
      rw [integral_plus_expansion hA hB hperm, mass_eq_moments hn hA hperm, beta]
      ring

/-- The KY bounds on beta, on an arbitrary measure with the stated integrable moments. -/
theorem beta_bounds (hn : ∀ᵐ x ∂μ, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1)
    (hS : ∀ᵐ x ∂μ, 0 ≤ S x)
    (hA : ∀ i j, Integrable (weightedSquare S n T i j) μ)
    (hB : ∀ i j, Integrable (weightedCross S n T i j) μ)
    (hperm : PermutationMoments μ S n T) :
    -(mass μ S T) / 2 ≤ beta μ S n T ∧ beta μ S n T ≤ mass μ S T / 4 := by
  constructor
  · have h : 0 ≤ mass μ S T + 2 * beta μ S n T := by
      rw [mass_add_two_beta hn hA hB hperm]
      apply integral_nonneg_of_ae
      filter_upwards [hS] with x hx
      exact mul_nonneg hx (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  · have h : 0 ≤ mass μ S T - 4 * beta μ S n T := by
      rw [mass_sub_four_beta hn hA hB hperm]
      apply integral_nonneg_of_ae
      filter_upwards [hS] with x hx
      exact mul_nonneg hx (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
    linarith

end Bolza.KYBall.BetaIntegral
