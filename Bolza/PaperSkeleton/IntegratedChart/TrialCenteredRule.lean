/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin
import Bolza.KYFiniteReplay.TrialCentering

/-! The checked rule comparison bounds the centered deficit whenever the
native shifted identity has been supplied for the same trial. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialCenteredRule

open LengthMap (HalfLengths)
open KYBall.KYNativeZQuadrature (Rule)
open TrialTaylor.Compare (Dat4 RuleBound pol)
open TrialTaylor.Rule (nodes)
open TrialTaylor.Model (form tφ tU qv)
open TrialSquare.Base (Int4 threshold evenShift oddUnshifted)

/-- The five mean entries have a common signed correction. Their comparison
with the stored rows accounts for both the model error and the Gauss error.
The native moments enter through the exact shifted identity. The real
area error budget may be any upper bound for the stored budget. -/
theorem centered_le (H : HalfLengths) (hH : H.Long) (Q : Rule 23)
    (D : Dat4) (ξ : Fin 3 → ℝ) (hRule : RuleBound D ξ (nodes Q.nodes Q.weights H))
    (U : ℝ) (hBudget : (D.u : ℝ) / 2 ^ 100 ≤ U) (hBelow : U < Real.pi) :
    ∃ m : Fin 5 → ℝ,
      (∀ i, |m i - qv ξ (D.tH.getD i []) / 2 ^ 40| ≤ (D.η : ℝ) / 2 ^ 40 +
        1 / 100000000) ∧
      ∀ (a : Fin 5 → ℝ) (b : Fin 3 → ℝ) (energy mass nativeMean : ℝ),
        (∀ c : ℝ, energy - threshold * mass + 2 * threshold * c * nativeMean -
          threshold * (2 * Real.pi) * c ^ 2 =
            Int4 (evenShift H.len a c) + Int4 (oddUnshifted H.len b)) →
        energy - threshold * mass + threshold * nativeMean ^ 2 / (2 * Real.pi) ≤
          (∑ i, ∑ j, a i * a j * pol ξ 0 D.tP i j) +
          (∑ i, ∑ j, b i * b j * pol ξ 5 D.tQ i j) -
          ((D.ρ : ℝ) / 2 ^ 40 - 35 / 1000000) *
            ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) +
          threshold * (∑ i, a i * m i) ^ 2 / (2 * Real.pi - 2 * U) := by
  obtain ⟨l, _, _, hu, hMean, hEven, hOdd⟩ := hRule
  let ρ : ℝ := (D.ρ : ℝ) / 2 ^ 40
  let P (y : Fin 5 → ℝ) : ℝ := ∑ i, ∑ j, y i * y j * pol ξ 0 D.tP i j
  let R (y : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, y i * y j * pol ξ 5 D.tQ i j
  have hEven' (y : Fin 5 → ℝ) (c : ℝ) :
      ((nodes Q.nodes Q.weights H).map (form 0 y c)).sum ≤
        P y - ρ * ∑ i, y i ^ 2 + 2 * threshold * c * ∑ i, y i * tφ l i -
          threshold * c ^ 2 *
            (((nodes Q.nodes Q.weights H).map fun q => q.2.W * q.1.2.2.2).sum - 2 * U) := by
    have h : ((nodes Q.nodes Q.weights H).map (form 0 y c)).sum ≤
        P y - ρ * ∑ i, y i ^ 2 + 2 * threshold * c * ∑ i, y i * tφ l i -
          threshold * c ^ 2 *
            (((nodes Q.nodes Q.weights H).map fun q => q.2.W * q.1.2.2.2).sum - 2 * tU l) :=
      hEven y c
    refine h.trans ?_
    have hΛ : 0 ≤ threshold := by norm_num [threshold]
    have hU : tU l ≤ U := hu.trans hBudget
    have hTwo := mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 2)
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hTwo _)
        (mul_nonneg hΛ (sq_nonneg c))) _
  obtain ⟨e, he, hExact⟩ := TrialQuadratureJoin.exact_even H hH Q hEven'
  refine ⟨fun i => tφ l i + e i, ?_, ?_⟩
  · intro i
    have h := abs_add_le (tφ l i - qv ξ (D.tH.getD i []) / 2 ^ 40) (e i)
    rw [show tφ l i + e i - qv ξ (D.tH.getD i []) / 2 ^ 40 =
      (tφ l i - qv ξ (D.tH.getD i []) / 2 ^ 40) + e i by ring]
    exact h.trans (add_le_add (hMean i i.isLt) (he i))
  · intro a b energy mass nativeMean hNative
    have hB := TrialQuadratureJoin.exact_odd H hH Q (P := R) (ρ := ρ) hOdd b
    have hU : 2 * U < 2 * Real.pi :=
      mul_lt_mul_of_pos_left hBelow (two_pos : (0 : ℝ) < 2)
    refine KYFiniteReplay.TrialCentering.centered_le_of_shifts threshold (2 * Real.pi) U
      energy mass nativeMean (P a + R b - (ρ - 35 / 1000000) *
        ((∑ i, a i ^ 2) + ∑ i, b i ^ 2)) (∑ i, a i * (tφ l i + e i))
      (by norm_num [threshold]) (mul_pos two_pos Real.pi_pos) hU ?_
    intro c
    rw [hNative c]
    exact (add_le_add (hExact a c) hB).trans_eq (by ring)

end Bolza.PaperSkeleton.IntegratedChart.TrialCenteredRule

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialCenteredRule.centered_le
