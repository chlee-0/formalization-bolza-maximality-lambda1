/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeRows

/-! Analyticity of the trial derivative formulas under their local denominator guards. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeAnalytic

open Complex
open scoped BigOperators
open OctagonResidualTrial (coefficients)
open KYNativeZMassComplexTrial (radial klein angle polynomial_analytic)
open KYNativeZDerivativeRows
open KYNativeZEllipseDisk (root)
open private analyticAt_root from Bolza.KYBall.KYNativeZEllipseDisk

private theorem finiteSum {p : ℂ} (n : ℕ) (F : ℕ → ℂ → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) p) :
    AnalyticAt ℂ (fun z => ∑ i ∈ Finset.range n, F i z) p := by
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) p)
  | succ n ih =>
    have hSum : AnalyticAt ℂ (fun z => (∑ i ∈ Finset.range n, F i z) + F n z) p :=
      ih.add (hF n)
    simpa only [Finset.sum_range_succ] using hSum

private theorem polynomial_partials_analyticAt {s w : ℂ → ℂ} {p : ℂ}
    (hs : AnalyticAt ℂ s p) (hw : AnalyticAt ℂ w p) :
    AnalyticAt ℂ (fun z => polynomialS (s z) (w z)) p ∧
      AnalyticAt ℂ (fun z => polynomialW (s z) (w z)) p := by
  have hs' : AnalyticAt ℂ (fun z => s z - 3 / 5) p := hs.sub analyticAt_const
  have hTable : AnalyticAt ℂ (fun z => tableC (s z) (w z)) p := by
    unfold tableC
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (analyticAt_const.mul (hs'.pow i)).mul (hw.pow j)
  have hTableS : AnalyticAt ℂ (fun z => tableS (s z) (w z)) p := by
    unfold tableS
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (analyticAt_const.mul (analyticAt_const.mul (hs'.pow (i - 1)))).mul (hw.pow j)
  have hTableW : AnalyticAt ℂ (fun z => tableW (s z) (w z)) p := by
    unfold tableW
    apply finiteSum
    intro j
    apply finiteSum
    intro i
    exact (analyticAt_const.mul (hs'.pow i)).mul (analyticAt_const.mul (hw.pow (j - 1)))
  have h2 : AnalyticAt ℂ (fun z => 2 - s z) p := analyticAt_const.sub hs
  have h4 : AnalyticAt ℂ (fun z => 4 - 3 * s z) p :=
    analyticAt_const.sub (analyticAt_const.mul hs)
  have hSide : AnalyticAt ℂ (fun z => (1 - s z) * (2 - s z) ^ 2 + w z) p :=
    ((analyticAt_const.sub hs).mul (h2.pow 2)).add hw
  exact ⟨((hSide.mul hTableS).sub ((h2.mul h4).mul hTable)).div_const,
    ((hSide.mul hTableW).add hTable).div_const⟩

private theorem trial_geometry_analyticAt {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hDen : 1 + f p * g p ≠ 0) :
    AnalyticAt ℂ (fun z => radial (f z) (g z)) p ∧
      AnalyticAt ℂ (fun z => klein (f z) (g z)) p ∧
      AnalyticAt ℂ (fun z => klein (g z) (f z)) p ∧
      AnalyticAt ℂ (fun z => angle (f z) (g z)) p := by
  have hDenA : AnalyticAt ℂ (fun z => 1 + f z * g z) p := analyticAt_const.add (hf.mul hg)
  have hRadial : AnalyticAt ℂ (fun z => radial (f z) (g z)) p :=
    (analyticAt_const.sub (hf.mul hg)).div hDenA hDen
  have hKlein : AnalyticAt ℂ (fun z => klein (f z) (g z)) p :=
    (analyticAt_const.mul hf).div hDenA hDen
  have hPartner : AnalyticAt ℂ (fun z => klein (g z) (f z)) p := by
    have h : AnalyticAt ℂ (fun z => 2 * g z / (1 + f z * g z)) p :=
      (analyticAt_const.mul hg).div hDenA hDen
    simpa only [klein, mul_comm (g _) (f _)] using h
  exact ⟨hRadial, hKlein, hPartner, ((hKlein.pow 4).add (hPartner.pow 4)).div_const⟩

private theorem trial_polynomials_analyticAt {f g : ℂ → ℂ} {p : ℂ}
    (hr : AnalyticAt ℂ (fun z => radial (f z) (g z)) p)
    (hAngle : AnalyticAt ℂ (fun z => angle (f z) (g z)) p) :
    AnalyticAt ℂ (fun z => trialPoly (f z) (g z)) p ∧
    AnalyticAt ℂ (fun z => polynomialS (sideC (f z) (g z)) (angle (f z) (g z) ^ 2 / 4)) p ∧
    AnalyticAt ℂ (fun z => polynomialW (sideC (f z) (g z)) (angle (f z) (g z) ^ 2 / 4)) p := by
  have hS : AnalyticAt ℂ (fun z => sideC (f z) (g z)) p :=
    analyticAt_const.mul (analyticAt_const.sub (hr.pow 2))
  have hW : AnalyticAt ℂ (fun z => angle (f z) (g z) ^ 2 / 4) p := (hAngle.pow 2).div_const
  have hP : AnalyticAt ℂ (fun z => trialPoly (f z) (g z)) p := by
    unfold trialPoly
    exact polynomial_analytic hS hW
  exact ⟨hP, polynomial_partials_analyticAt hS hW⟩

private theorem derivative_expression_analyticAt
    {r k l a P Ps Pw : ℂ → ℂ} {p : ℂ}
    (hr : AnalyticAt ℂ r p) (hk : AnalyticAt ℂ k p) (hl : AnalyticAt ℂ l p)
    (ha : AnalyticAt ℂ a p) (hP : AnalyticAt ℂ P p)
    (hPs : AnalyticAt ℂ Ps p) (hPw : AnalyticAt ℂ Pw p) (hDen : 1 + r p ≠ 0) :
    AnalyticAt ℂ (fun z =>
      let A := 2 * (Real.sqrt 2 : ℂ) * r z ^ 2 * Ps z - 3 / 2 * P z
      let B := r z ^ 2 * a z * Pw z / 2
      l z * (r z * A - 4 * a z * B / (1 + r z)) + 4 * B * k z ^ 3) p := by
  have hA : AnalyticAt ℂ
      (fun z => 2 * (Real.sqrt 2 : ℂ) * r z ^ 2 * Ps z - 3 / 2 * P z) p :=
    ((analyticAt_const.mul (hr.pow 2)).mul hPs).sub (analyticAt_const.mul hP)
  have hB : AnalyticAt ℂ (fun z => r z ^ 2 * a z * Pw z / 2) p :=
    (((hr.pow 2).mul ha).mul hPw).div_const
  have hFourA : AnalyticAt ℂ (fun z => 4 * a z) p := analyticAt_const.mul ha
  have hCorrection := (hFourA.mul hB).div (analyticAt_const.add hr) hDen
  exact (hl.mul ((hr.mul hA).sub hCorrection)).add
    ((analyticAt_const.mul hB).mul (hk.pow 3))

/-- The radial factor, trial polynomial and root-free derivative have a common guard. -/
theorem trial_factors_analyticAt {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hDen : 1 + f p * g p ≠ 0) :
    AnalyticAt ℂ (fun z => radial (f z) (g z)) p ∧
      AnalyticAt ℂ (fun z => trialPoly (f z) (g z)) p ∧
      AnalyticAt ℂ (fun z => trialDeriv (f z) (g z)) p := by
  obtain ⟨hr, hk, hl, ha⟩ := trial_geometry_analyticAt hf hg hDen
  obtain ⟨hP, hPs, hPw⟩ := trial_polynomials_analyticAt hr ha
  refine ⟨hr, hP, ?_⟩
  unfold trialDeriv
  exact derivative_expression_analyticAt hr hk hl ha hP hPs hPw (one_add_radial_ne_zero hDen)

/-- The derivative of the trial square and its phase need no root guard. -/
theorem column_square_analyticAt {f g phase : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (hPhase : AnalyticAt ℂ phase p)
    (hDen : 1 + f p * g p ≠ 0) :
    AnalyticAt ℂ (fun z => (Column.mk (f z) (g z) (phase z) 1).square) p := by
  obtain ⟨hr, hP, hG⟩ := trial_factors_analyticAt hf hg hDen
  exact ((analyticAt_const.mul (hr.pow 2)).mul hP).mul (hPhase.mul hG)

/-- The unpaired coframe derivative also needs the principal root guard. -/
theorem column_value_analyticAt {f g phase : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (hPhase : AnalyticAt ℂ phase p)
    (hDen : 1 + f p * g p ≠ 0) (hRoot : 0 < (radial (f p) (g p)).re) :
    AnalyticAt ℂ (fun z => (Column.mk (f z) (g z) (phase z) 1).value) p := by
  obtain ⟨hr, _, hG⟩ := trial_factors_analyticAt hf hg hDen
  exact (analyticAt_root hr hRoot).mul (hPhase.mul hG)

end Bolza.KYBall.KYNativeZDerivativeAnalytic

#print axioms Bolza.KYBall.KYNativeZDerivativeAnalytic.trial_factors_analyticAt
#print axioms Bolza.KYBall.KYNativeZDerivativeAnalytic.column_square_analyticAt
#print axioms Bolza.KYBall.KYNativeZDerivativeAnalytic.column_value_analyticAt
