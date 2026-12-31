/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYRatioSchwarzian

/-! Compare the logarithmic and iterated-derivative Schwarzian formulas. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCSchwarzianFormula

open KYBall.KYRatioSchwarzian (logDerivative schwarzian)

/-- The iterated-derivative formula used by RiemannDynamics. -/
def iterated (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv 3 f z / deriv f z - (3 / 2) * (iteratedDeriv 2 f z / deriv f z) ^ 2

/-- The provider and the native construction use the same Schwarzian on a
regular holomorphic germ. -/
theorem schwarzian_eq_iterated {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    schwarzian f z = iterated f z := by
  have h := (hf.deriv.deriv.differentiableAt.hasDerivAt.div
    hf.deriv.differentiableAt.hasDerivAt hd).deriv
  change deriv (logDerivative (deriv f)) z = _ at h
  have h₂ : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h₃ : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, h₂]
  rw [schwarzian, h]
  simp only [iterated, h₂, h₃, logDerivative]
  field_simp [hd] <;> ring

end Bolza.PaperSkeleton.ThetaChart.QCSchwarzianFormula

#print axioms Bolza.PaperSkeleton.ThetaChart.QCSchwarzianFormula.schwarzian_eq_iterated
