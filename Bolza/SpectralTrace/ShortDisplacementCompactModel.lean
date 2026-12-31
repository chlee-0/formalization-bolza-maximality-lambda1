/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.ShortDisplacementScalars
public import Bolza.SpectralTrace.ShortDisplacementWord
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementCompactModel

open scoped ComplexConjugate
open ShortDisplacementScalars ShortDisplacementWord

def suMatrix (x y : ℂ) : Mat ℂ := !![x, y; -conj y, conj x]

private theorem su_mul (x y u v : ℂ) :
    suMatrix x y * suMatrix u v = suMatrix (x * u - y * conj v) (x * v + y * conj u) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [suMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem su_det (x y : ℂ) :
    (suMatrix x y).det = ((Complex.normSq x + Complex.normSq y : ℝ) : ℂ) := by
  rw [suMatrix, Matrix.det_fin_two_of, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

def offDiagonalScale : ℝ := Real.sqrt (1 + s)
def rotationDiagonal : ℂ := ⟨d / 2, -(1 / 2)⟩
def rotationOffDiagonal : ℂ := ((offDiagonalScale / 2 : ℝ) : ℂ)

private theorem r_sq : offDiagonalScale ^ 2 = 1 + s := Real.sq_sqrt (by linarith [s_lo])

private theorem compact_det : (suMatrix rotationDiagonal rotationOffDiagonal).det = 1 := by
  rw [su_det]
  have h : Complex.normSq rotationDiagonal + Complex.normSq rotationOffDiagonal = 1 := by
    simp [rotationDiagonal, rotationOffDiagonal, Complex.normSq_apply]
    nlinarith [d_sq, r_sq]
  rw [h, Complex.ofReal_one]

private theorem compact_trace_AB :
    Matrix.trace (suMatrix Complex.I 0 * suMatrix rotationDiagonal rotationOffDiagonal) = 1 := by
  rw [su_mul, suMatrix, Matrix.trace_fin_two_of]
  apply Complex.ext <;>
    simp [rotationDiagonal, Complex.mul_re, Complex.mul_im] <;> ring

/-- At the embedding with rotation trace `d`, the two lifts are in SU(2). -/
def compactModel : Model ℂ :=
  modelOfTraces (-((s : ℝ) : ℂ)) (d : ℂ) (suMatrix Complex.I 0) (suMatrix rotationDiagonal rotationOffDiagonal)
    (by exact_mod_cast (show d * d = 2 + -s by rw [← pow_two, d_sq, sub_eq_add_neg]))
    (by simp [su_det, Complex.normSq_apply])
    (by exact compact_det)
    (by simp [suMatrix, Matrix.trace_fin_two_of])
    (by apply Complex.ext <;> simp [suMatrix, rotationDiagonal, Matrix.trace_fin_two_of] <;> ring)
    (by exact compact_trace_AB)

private theorem word_su (w : List Bool) :
    ∃ x y : ℂ, word compactModel.A compactModel.B w = suMatrix x y := by
  induction w with
  | nil => exact ⟨1, 0, by simp [word, suMatrix, Matrix.one_fin_two]⟩
  | cons k w ih =>
    obtain ⟨x, y, h⟩ := ih
    cases k
    · rw [word, h]
      change ∃ u v : ℂ, suMatrix x y * suMatrix Complex.I 0 = suMatrix u v
      exact ⟨_, _, su_mul x y Complex.I 0⟩
    · rw [word, h]
      change ∃ u v : ℂ, suMatrix x y * suMatrix rotationDiagonal rotationOffDiagonal = suMatrix u v
      exact ⟨_, _, su_mul x y rotationDiagonal rotationOffDiagonal⟩

private theorem word_det (w : List Bool) :
    (word compactModel.A compactModel.B w).det = 1 := by
  induction w with
  | nil => simp [word]
  | cons k w ih =>
    rw [word, Matrix.det_mul, ih, one_mul]
    cases k
    · change (suMatrix Complex.I 0).det = 1
      simp [su_det, Complex.normSq_apply]
    · exact compact_det

/-- The compact conjugate trace is real and lies in the closed interval `[-2, 2]`. -/
theorem compact_trace_bound (w : List Bool) :
    |(Matrix.trace (word compactModel.A compactModel.B w)).re| ≤ 2 := by
  obtain ⟨x, y, h⟩ := word_su w
  have hdet := word_det w
  rw [h, su_det] at hdet
  have hs : Complex.normSq x + Complex.normSq y = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hdet
  have hx : Complex.normSq x ≤ 1 := by linarith [Complex.normSq_nonneg y]
  have hre : |x.re| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    rw [Complex.normSq_apply] at hx
    nlinarith [sq_nonneg x.im]
  rw [h, suMatrix, Matrix.trace_fin_two_of]
  simp only [Complex.add_re, Complex.conj_re]
  rw [← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end Bolza.SpectralTrace.ShortDisplacementCompactModel
