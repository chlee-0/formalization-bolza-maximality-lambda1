/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22BlockInputs

/-! Turn the physical order-23 trial estimate into the trial part of a replay
block enclosure. The supplied coefficients must realize the corrected
quadratic and signed mean rows at each length. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialInputs

open Analytic (Block Coefficients Lower eval lowerEntry trialColumn)
open Basic (Trial)
open PaperSkeleton.Theta (Lengths Triple)
open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart
open LengthMap (HalfLengths ofLen ofLen_len)
open LengthBlockEnclosure (TrialBound lengths_in_range)
open TrialTaylor.Compare (Dat4 RuleBound pol)
open TrialTaylor.Rule (nodes)
open TrialSquare.Base (quadratic mean threshold)
open TrialPhysical.CenteredDeficit (rows rows_le_of_rule)
open Order22PhysicalComparison (problem)
open scoped BigOperators

/-- The length model on a block inside the supported range. -/
def lengthModel (B : Block)
    (hcenter : ∀ i, (2795 / 1000 : ℚ) ≤ B.center i ∧ B.center i ≤ 3445 / 1000)
    (l : Lengths) (hl : B.contains l) : HalfLengths :=
  ofLen l.val l.property (fun i => (lengths_in_range B l hl hcenter i).2)

/-- The nonnegative diagonal correction after the quadrature error. -/
def correction (D : Dat4) : ℝ := max 0 (35 / 1000000 - (D.ρ : ℝ) / 2 ^ 40)

private theorem quadratic_of_entries {n : Nat} (y : Fin n → ℝ)
    (R : Lower n → ℝ) (A : Fin n → Fin n → ℝ) (δ : ℝ)
    (hR : ∀ i j, R (lowerEntry i j) = A i j + if i = j then δ else 0) :
    quadratic R y = (∑ i, ∑ j, y i * y j * A i j) + δ * ∑ i, y i ^ 2 := by
  unfold quadratic
  simp_rw [hR, mul_add, add_mul, Finset.sum_add_distrib]
  have hA (i : Fin n) :
      (∑ j, y i * A i j * y j) = ∑ j, y i * y j * A i j := by
    exact Finset.sum_congr rfl fun j _ => by ring
  have hD (i : Fin n) :
      (∑ j : Fin n, y i * (if i = j then δ else 0) * y j) = δ * y i ^ 2 := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  simp_rw [hA, hD, Finset.mul_sum]

/-- The analytic rule and the corrected rows give the native trial bound. -/
theorem trialBound_of_rule (B : Block)
    (hcenter : ∀ i, (2795 / 1000 : ℚ) ≤ B.center i ∧ B.center i ≤ 3445 / 1000)
    (Q : Rule 23) (D : Dat4) (U : ℝ) (hU : B.U.contains U)
    (hUzero : 0 ≤ U) (hBelow : U < Real.pi) (hBudget : (D.u : ℝ) / 2 ^ 100 ≤ U)
    (rules : ∀ (l : Lengths) (hl : B.contains l),
      RuleBound D (B.xi l) (nodes Q.nodes Q.weights (lengthModel B hcenter l hl)))
    (coeffs : ∀ (l : Lengths), B.contains l → ∀ (m : Fin 5 → ℝ),
      (∀ i, |m i - TrialTaylor.Model.qv (B.xi l) (D.tH.getD i []) / 2 ^ 40| ≤
        (D.η : ℝ) / 2 ^ 40 + 1 / 100000000) →
      ∃ a : Coefficients, (∀ e k, (B.P e k).contains (a.P e k)) ∧
        (∀ i k, (B.H i k).contains (a.H i k)) ∧
        (∀ i j : Fin 5, eval (a.P (.inl (lowerEntry i j))) (B.xi l) =
          pol (B.xi l) 0 D.tP i j + if i = j then correction D else 0) ∧
        (∀ i j : Fin 3, eval (a.P (.inr (lowerEntry i j))) (B.xi l) =
          pol (B.xi l) 5 D.tQ i j + if i = j then correction D else 0) ∧
        (∀ i, eval (a.H i) (B.xi l) = m i)) : TrialBound problem B := by
  refine ⟨U, hU, hUzero, hBelow, ?_⟩
  intro l hl
  let J := lengthModel B hcenter l hl
  have hLen : J.len = l.val := ofLen_len _ _ _
  have hLong : J.Long := (HalfLengths.long_iff J).mpr (by
    rw [hLen]
    exact fun i => (lengths_in_range B l hl hcenter i).1)
  obtain ⟨m, hm, hRows⟩ := rows_le_of_rule J hLong Q D (B.xi l) (rules l hl) U hBudget hBelow
  obtain ⟨a, hP, hH, hEven, hOdd, hMean⟩ := coeffs l hl m hm
  refine ⟨a, hP, hH, ?_⟩
  intro u z
  let y := trialColumn u z
  let ye : Fin 5 → ℝ := fun i => y (.inl i)
  let yo : Fin 3 → ℝ := fun i => y (.inr i)
  have hDef : problem.trialDeficit ⟨l, u⟩ z = rows l.val u z :=
    NativeRayleigh.deficit_eq_rows ⟨l, u⟩ z (fun i => (lengths_in_range B l hl hcenter i).2)
  have hExact := hRows u z
  rw [hLen] at hExact
  have hQuad := (TrialSquare.coefficients_contract a (B.xi l) u z).1
  rw [quadratic_of_entries ye _ _ _ hEven, quadratic_of_entries yo _ _ _ hOdd] at hQuad
  have hM := (TrialSquare.coefficients_contract a (B.xi l) u z).2
  simp only [mean, hMean] at hM
  have hDiag : (35 / 1000000 - (D.ρ : ℝ) / 2 ^ 40) *
      ((∑ i, ye i ^ 2) + ∑ i, yo i ^ 2) ≤
      correction D * ((∑ i, ye i ^ 2) + ∑ i, yo i ^ 2) :=
    mul_le_mul_of_nonneg_right
      (le_max_right 0 (35 / 1000000 - (D.ρ : ℝ) / 2 ^ 40))
      (show 0 ≤ (∑ i, ye i ^ 2) + ∑ i, yo i ^ 2 by positivity)
  change problem.trialDeficit ⟨l, u⟩ z ≤ a.quadratic (B.xi l) y +
    (383818 / 100000) / (2 * Real.pi - 2 * U) * (a.mean (B.xi l) y) ^ 2
  rw [hDef, hQuad, hM]
  apply hExact.trans
  unfold threshold
  dsimp only [ye, yo, y] at hDiag ⊢
  simp only [div_eq_mul_inv]
  ring_nf at hDiag ⊢ <;> linarith only [hDiag]

end Bolza.KYFiniteReplay.Order22TrialInputs

#print axioms Bolza.KYFiniteReplay.Order22TrialInputs.trialBound_of_rule
