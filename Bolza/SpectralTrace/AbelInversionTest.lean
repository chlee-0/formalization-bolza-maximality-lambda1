/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Even
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-! Hejhal I, Proposition 4.1(ii), converts the even line test `g` into the
function `Q` on the nonnegative point-pair argument. -/

noncomputable section

open Set

namespace Bolza.SpectralTrace.AbelInversionTest

/-- The point-pair argument at hyperbolic displacement `s`. -/
def pointPairArg (s : ℝ) : ℝ := 2 * (Real.cosh s - 1)

theorem pointPairArg_eq_exp (s : ℝ) : pointPairArg s = Real.exp s + Real.exp (-s) - 2 := by
  rw [pointPairArg, Real.cosh_eq]
  ring

private theorem pointPairArg_eq_sq (s : ℝ) : pointPairArg s = (2 * Real.sinh (s / 2)) ^ 2 := by
  rw [pointPairArg, Real.cosh_eq_one_add_two_mul_sinh_half_sq]
  ring

theorem pointPairArg_nonneg (s : ℝ) : 0 ≤ pointPairArg s := by
  rw [pointPairArg_eq_sq]
  exact sq_nonneg _

/-- The function `Q` specified by the even line test `g`. Only `u ≥ 0` is used. -/
def testQ (g : ℝ → ℝ) (u : ℝ) : ℝ := g (Real.arcosh (1 + u / 2))

theorem testQ_pointPairArg {g : ℝ → ℝ} (hg : g.Even) (s : ℝ) :
    testQ g (pointPairArg s) = g s := by
  have hx : 1 + pointPairArg s / 2 = Real.cosh s := by
    unfold pointPairArg
    ring
  rw [testQ, hx, ← Real.cosh_abs s, Real.arcosh_cosh (abs_nonneg s)]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, hg s]

/-- A `C²` even line test gives a `C¹` function of the point-pair argument,
including at zero. Apply Whitney's square-factorization to the even function
`x ↦ g (2 * arsinh (x / 2))`. -/
theorem testQ_contDiffOn {g : ℝ → ℝ} (hg : g.Even) (hC : ContDiff ℝ 2 g) :
    ContDiffOn ℝ 1 (testQ g) (Ici 0) := by
  let e : ℝ → ℝ := fun x => g (2 * Real.arsinh (x / 2))
  have he : e.Even := by
    intro x
    change g (2 * Real.arsinh (-x / 2)) = g (2 * Real.arsinh (x / 2))
    rw [neg_div, Real.arsinh_neg, mul_neg, hg]
  have hinner : ContDiff ℝ 2 (fun x : ℝ => 2 * Real.arsinh (x / 2)) :=
    contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const 2))
  have hCe : ContDiff ℝ 2 e := hC.comp hinner
  obtain ⟨Q, hQ, hsq⟩ := he.exists_contDiff_apply_sq_eq (k := 1) (by simpa using hCe)
  have hQ₁ : ContDiffOn ℝ 1 Q (Ici 0) := hQ.contDiffOn
  refine hQ₁.congr fun u hu => ?_
  let s := Real.arcosh (1 + u / 2)
  have hu' : 1 ≤ 1 + u / 2 := by linarith [mem_Ici.mp hu]
  have hs : pointPairArg s = u := by
    dsimp [pointPairArg, s]
    rw [Real.cosh_arcosh hu']
    ring
  calc
    testQ g u = g s := rfl
    _ = Q ((2 * Real.sinh (s / 2)) ^ 2) := by
      rw [hsq]
      change g s = g (2 * Real.arsinh ((2 * Real.sinh (s / 2)) / 2))
      rw [show 2 * Real.sinh (s / 2) / 2 = Real.sinh (s / 2) by ring, Real.arsinh_sinh,
        show 2 * (s / 2) = s by ring]
    _ = Q u := congrArg Q ((pointPairArg_eq_sq s).symm.trans hs)

/-- The right cutoff in Hejhal's variable is `2 * (cosh R - 1)`. -/
theorem testQ_eq_zero_of_lt {g : ℝ → ℝ} {R u : ℝ}
    (hg : ∀ s, R < |s| → g s = 0) (hu : pointPairArg R < u) : testQ g u = 0 := by
  have hc : Real.cosh R < 1 + u / 2 := by
    unfold pointPairArg at hu
    linarith
  have h1 : 1 ≤ 1 + u / 2 := (Real.one_le_cosh R).trans hc.le
  have hR := (Real.abs_lt_arcosh_iff h1).2 hc
  exact hg _ ((le_abs_self R).trans_lt (hR.trans_le (le_abs_self _)))

end Bolza.SpectralTrace.AbelInversionTest
