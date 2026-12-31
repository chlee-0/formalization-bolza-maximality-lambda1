/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.ShortDisplacementNativeModel
public import Bolza.SpectralTrace.ShortDisplacementCompactModel
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementTrace

open Polynomial
open ShortDisplacementScalars ShortDisplacementWord ShortDisplacementCompactModel
open ShortDisplacementNativeModel

private theorem evaluate_quadratic (p : ℤ[X]) :
    ∃ a b : ℤ, ∀ t : ℝ, t ^ 2 = 2 →
      evaluate t p = (a : ℝ) + b * t := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a, 0, fun t _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨u, v, hq⟩ := hq
    exact ⟨a + u, b + v, fun t ht => by rw [map_add, hp t ht, hq t ht]; push_cast; ring⟩
  | monomial n a ih =>
    obtain ⟨u, v, ih⟩ := ih
    refine ⟨2 * v, u, fun t ht => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, ih t ht, evaluate_X]
    push_cast
    linear_combination (v : ℝ) * ht

private theorem evaluate_complex_real (t : ℝ) (p : ℤ[X]) :
    evaluate (t : ℂ) p = (evaluate t p : ℂ) := by
  have he : evaluate (t : ℂ) = Complex.ofRealHom.comp (evaluate t) := by
    apply Polynomial.ringHom_ext
    · intro n
      simp
    · simp
  exact DFunLike.congr_fun he p

/-- The trace interval between two and the threshold `1 + s` is empty
for the actual generated matrix words. -/
theorem trace_le_two (w : List Bool)
    (h : |Matrix.trace (liftWord w : Mat ℝ)| < 1 + s) :
    |Matrix.trace (liftWord w : Mat ℝ)| ≤ 2 := by
  let f := tracePolynomial (coordinates w)
  obtain ⟨a, b, hf⟩ := evaluate_quadratic f
  have hreal := word_trace nativeModel w
  change Matrix.trace (word nativeModel.A nativeModel.B w) =
    (if (coordinates w).odd then c else 1) * evaluate s f at hreal
  rw [hf s s_sq] at hreal
  have hcomplex := word_trace compactModel w
  change Matrix.trace (word compactModel.A compactModel.B w) =
    (if (coordinates w).odd then (d : ℂ) else 1) * evaluate (-(s : ℂ)) f at hcomplex
  rw [← Complex.ofReal_neg, evaluate_complex_real, hf (-s) (by simpa using s_sq)] at hcomplex
  have hc := compact_trace_bound w
  rw [hcomplex] at hc
  rw [coe_liftWord, hreal] at h ⊢
  cases hpar : (coordinates w).odd
  · simp only [hpar, Bool.false_eq_true, if_false, one_mul] at h ⊢
    refine even_gap a b ?_ h
    simpa only [hpar, Bool.false_eq_true, if_false, one_mul, Complex.ofReal_re,
      mul_neg, ← sub_eq_add_neg] using hc
  · simp only [hpar, ↓reduceIte] at h ⊢
    refine odd_gap a b ?_ h
    simpa only [hpar, ↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_neg, ← sub_eq_add_neg] using hc

end Bolza.SpectralTrace.ShortDisplacementTrace
