/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Integrands

/-! Order-23 product Gauss errors on the supported length range.
The quadratic estimates keep a single analytic form for each fixed `y`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices

open LengthMap MeasureTheory ThinPartVertexGaussTensor
open KYBall.KYNativeZQuadrature (Rule)
open TrialRows (Piece)
open Integrands EllipseBounds Quadrature
open Basis (bB)
open KYFiniteReplay.Analytic (Basis)
open scoped BigOperators

/-- the exact integral over the four squares -/
def Int4 (f : Piece → ℝ × ℝ → ℝ) : ℝ := ∑ s, ∫ x in openSq, f s x
def Sum4 (Q : Rule 23) (f : Piece → ℝ × ℝ → ℝ) : ℝ := ∑ s, tensorRule (f s) 0 1 0 1 23 23 Q.nodes Q.weights Q.nodes Q.weights

variable {H : HalfLengths}

theorem form_error (hH : H.Long) (Q : Rule 23) {n : ℕ} {b : Fin n → Basis} (y : Fin n → ℝ)
    (hr : 2 * 1 * (2 * 1335 * (∑ i, (bB br (b i)).2.1 ^ 2 + ∑ i, (bB br (b i)).2.2 ^ 2) + 383818 / 100000 * 512 * ∑ i, (bB br (b i)).1 ^ 2) ≤ (100000000 : ℝ))
    (hv : 2 * 1 * (2 * 1120 * (∑ i, (bB bv (b i)).2.1 ^ 2 + ∑ i, (bB bv (b i)).2.2 ^ 2) + 383818 / 100000 * 329 * ∑ i, (bB bv (b i)).1 ^ 2) ≤ (170000000 : ℝ))
    (ht : 2 * (9 / 8) * (2 * 111 * (∑ i, (bB bt (b i)).2.1 ^ 2 + ∑ i, (bB bt (b i)).2.2 ^ 2) + 383818 / 100000 * 399 * ∑ i, (bB bt (b i)).1 ^ 2) ≤ (15000000 : ℝ)) :
    |Int4 (gR b y H) - Sum4 Q (gR b y H)| ≤ 35 / 1000000 * ∑ i, y i ^ 2 := by
  have N0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine (fam_error hH (gfam b y H) Q (mul_nonneg (by norm_num) N0) (mul_nonneg (by norm_num) N0) (mul_nonneg (by norm_num) N0) (fun h => gC_le b y h hr) (fun h => gC_le b y h hv) (fun h => gC_le b y h ht)).trans ?_
  generalize (∑ i, y i ^ 2) = N at *
  norm_num; linarith
/-- **The error of the rule of order 23 for the five even functions and for the three odd functions**, as a bound of the quadratic form. -/
theorem form_error_even (hH : H.Long) (Q : Rule 23) (y : Fin 5 → ℝ) : |Int4 (gR .inl y H) - Sum4 Q (gR .inl y H)| ≤ 35 / 1000000 * ∑ i, y i ^ 2 :=
  form_error hH Q y
    (by norm_num [Fin.sum_univ_succ, bB, br])
    (by norm_num [Fin.sum_univ_succ, bB, bv])
    (by norm_num [Fin.sum_univ_succ, bB, bt])
theorem form_error_odd (hH : H.Long) (Q : Rule 23) (y : Fin 3 → ℝ) : |Int4 (gR .inr y H) - Sum4 Q (gR .inr y H)| ≤ 35 / 1000000 * ∑ i, y i ^ 2 :=
  form_error hH Q y (by simp [Fin.sum_univ_three, bB, br]; norm_num) (by simp [Fin.sum_univ_three, bB, bv]; norm_num) (by simp [Fin.sum_univ_three, bB, bt]; norm_num)
/-- **The error of the rule for each mean.** -/
theorem mean_error (hH : H.Long) (Q : Rule 23) (i : Fin 5) : |Int4 (mR (.inl i) H) - Sum4 Q (mR (.inl i) H)| ≤ 1 / 100000000 := by
  refine (fam_error hH (mfam (.inl i) H) Q (Mr := 10000) (Mv := 10000) (Mt := 10000) (by norm_num) (by norm_num) (by norm_num) (fun h => mC_le h ?_) (fun h => mC_le h ?_) (fun h => mC_le h ?_)).trans (by norm_num) <;>
    fin_cases i <;> simp [bB, br, bv, bt] <;> norm_num

/-- The mean estimate stated directly for the five pinned integrands. -/
theorem mean_error_rows (hH : H.Long) (Q : Rule 23) (i : Fin 5) :
    |Int4 (TrialRows.meanEntry H.len i) - Sum4 Q (TrialRows.meanEntry H.len i)| ≤
      1 / 100000000 := by
  have h : mR (.inl i) H = TrialRows.meanEntry H.len i :=
    funext fun s => funext fun x => mR_eq_meanEntry i H s x
  simpa only [h] using mean_error hH Q i

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices
