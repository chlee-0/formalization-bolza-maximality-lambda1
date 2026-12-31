/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialRows
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Batteries.Tactic.OpenPrivate

/-! Relate the stored frame derivatives to the derivative of the scalar
trial extension in the square coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet

open LengthMap (bolza bolza_len col col_apply rot rot_smul)
open LengthMap.Program (ref X Y Z om)
open TrialRows (Plane Piece)
open TrialSlices.Polynomial.Pol (rotL rotL_apply)

open private polynomialJet extension from Bolza.PaperSkeleton.IntegratedChart.TrialRows

theorem reference_chart_deriv (s : Piece) (x : Plane) :
    HasFDerivAt (Z ref s) (col (X ref s x) (om s x • Y ref s x)) x := by
  obtain ⟨a, b, _, h⟩ := bolza.charts
  have hZ : Z ref s = fun w => rotL a b (bolza.Z s w) := by
    funext w
    rw [← bolza_len, rotL_apply]
    exact (h s w).2.2
  have hX : X ref s x = rotL a b (bolza.X s x) := by
    rw [← bolza_len, rotL_apply]
    exact (h s x).1
  have hY : Y ref s x = rotL a b (bolza.Y s x) := by
    rw [← bolza_len, rotL_apply]
    exact (h s x).2.1
  have hw : om s x = LengthMap.HalfLengths.ω s x := by cases s <;> rfl
  rw [hZ, hX, hY, hw]
  refine ((rotL a b).hasFDerivAt.comp x (bolza.Z_deriv s x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, col_apply, map_add, map_smul]

private def scalarColumns (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem scalarColumns_apply (a b : ℝ) (v : Plane) :
    scalarColumns a b v = a * v.1 + b * v.2 := rfl

private theorem polynomial_deriv {U : Plane → ℝ} (hU : Differentiable ℝ U)
    (s : Piece) (x : Plane) :
    HasFDerivAt (fun y => (polynomialJet U s y).1)
      (scalarColumns (polynomialJet U s x).2.1 (om s x * (polynomialJet U s x).2.2)) x := by
  refine ((hU (Z ref s x)).hasFDerivAt.comp x (reference_chart_deriv s x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, col_apply, map_add, map_smul,
    polynomialJet, scalarColumns_apply, smul_eq_mul]
  ring

/-- The first stored derivative is the first square derivative. The second
square derivative includes the geometric weight of the second frame column. -/
theorem extension_deriv {U : Plane → ℝ} {tr dtr : Fin 3 → ℝ → ℝ}
    (hU : Differentiable ℝ U) (ht : ∀ j r, HasDerivAt (tr j) (dtr j r) r)
    (s : Piece) (x : Plane) :
    HasFDerivAt (fun y => (extension U tr dtr s y).1)
      (scalarColumns (extension U tr dtr s x).2.1
        (om s x * (extension U tr dtr s x).2.2)) x := by
  cases s with
  | none => exact polynomial_deriv hU none x
  | some j =>
    have hf : HasFDerivAt (fun y : Plane => y.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
    have hs : HasFDerivAt (fun y : Plane => y.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
    have he := hf.prodMk (hasFDerivAt_const (0 : ℝ) x)
    have hGap := ((ht j x.1).comp_hasFDerivAt x hf).sub
      ((polynomial_deriv hU (some j) (x.1, 0)).comp x he)
    have hCut := (hs.const_sub 1).pow 3
    refine ((polynomial_deriv hU (some j) x).add (hCut.mul hGap)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [extension, om, scalarColumns_apply, mul_comm, mul_left_comm, mul_assoc]
    <;> ring

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet.reference_chart_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.ReferenceJet.extension_deriv
