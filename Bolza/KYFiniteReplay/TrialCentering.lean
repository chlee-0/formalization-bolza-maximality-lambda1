/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The node inequality and centering step in the KY centred deficit bound.
Node models, true integrals and quadrature errors enter as separate data. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialCentering

/-- The error of the lower mass model contributes only to the
coefficient of the square of the centering shift. -/
theorem node_mass_shift_le (a aMinus err f t : ℝ)
    (hLower : aMinus ≤ a) (hUpper : a ≤ aMinus + 2 * err) :
    a * (-f ^ 2 + 2 * t * f) ≤ aMinus * (-f ^ 2 + 2 * t * f) + 2 * err * t ^ 2 := by
  have hNonneg := mul_nonneg (sub_nonneg.mpr hLower) (sq_nonneg (f - t))
  have hCap := mul_le_mul_of_nonneg_right
    (show a - aMinus ≤ 2 * err by linarith only [hUpper]) (sq_nonneg t)
  nlinarith only [hNonneg, hCap]

/-- A weighted product rule consumes the same upper Dirichlet model
and lower mass model at every shift. -/
theorem shifted_rule_le {ι : Type*} [Fintype ι] (w a aMinus err f K Kplus : ι → ℝ)
    (Λ t : ℝ) (hΛ : 0 ≤ Λ) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ i, K i ≤ Kplus i) (hLower : ∀ i, aMinus i ≤ a i)
    (hUpper : ∀ i, a i ≤ aMinus i + 2 * err i) :
    (∑ i, w i * (K i + Λ * (a i * (-f i ^ 2 + 2 * t * f i)))) ≤
      (∑ i, w i * (Kplus i + Λ * (aMinus i * (-f i ^ 2 + 2 * t * f i)))) +
        2 * Λ * (∑ i, w i * err i) * t ^ 2 := by
  calc
    _ ≤ ∑ i, w i * (Kplus i + Λ * (aMinus i * (-f i ^ 2 + 2 * t * f i) + 2 * err i * t ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hK i)
          (mul_le_mul_of_nonneg_left (node_mass_shift_le _ _ _ _ _ (hLower i) (hUpper i)) hΛ))
        (hw i)
    _ = ∑ i, (w i * (Kplus i + Λ * (aMinus i * (-f i ^ 2 + 2 * t * f i))) +
        (2 * Λ * t ^ 2) * (w i * err i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- Once the true quadrature errors have been added to the model
constants, eliminate the centering parameter by completing the square. -/
theorem centered_le_of_shifts (Λ A U energy mass mean P H : ℝ)
    (hΛ : 0 ≤ Λ) (hA : 0 < A) (hU : 2 * U < A)
    (hShift : ∀ t : ℝ, energy - Λ * mass + 2 * Λ * t * mean - Λ * A * t ^ 2 ≤
      P + 2 * Λ * t * H - Λ * (A - 2 * U) * t ^ 2) :
    energy - Λ * mass + Λ * mean ^ 2 / A ≤ P + Λ * H ^ 2 / (A - 2 * U) := by
  have hGap : 0 < A - 2 * U := sub_pos.mpr hU
  let t := mean / A
  have hAt : energy - Λ * mass + 2 * Λ * t * mean - Λ * A * t ^ 2 =
      energy - Λ * mass + Λ * mean ^ 2 / A := by
    dsimp [t]
    field_simp [hA.ne'] <;> ring
  have hSquare : 0 ≤ Λ * (A - 2 * U) * (t - H / (A - 2 * U)) ^ 2 :=
    mul_nonneg (mul_nonneg hΛ hGap.le) (sq_nonneg _)
  have hIdentity : Λ * (A - 2 * U) * (t - H / (A - 2 * U)) ^ 2 =
      (P + Λ * H ^ 2 / (A - 2 * U)) -
        (P + 2 * Λ * t * H - Λ * (A - 2 * U) * t ^ 2) := by
    field_simp [hGap.ne'] <;> ring
  rw [hIdentity] at hSquare
  rw [← hAt]
  exact (hShift t).trans (sub_nonneg.mp hSquare)

end Bolza.KYFiniteReplay.TrialCentering

#print axioms Bolza.KYFiniteReplay.TrialCentering.node_mass_shift_le
#print axioms Bolza.KYFiniteReplay.TrialCentering.shifted_rule_le
#print axioms Bolza.KYFiniteReplay.TrialCentering.centered_le_of_shifts
