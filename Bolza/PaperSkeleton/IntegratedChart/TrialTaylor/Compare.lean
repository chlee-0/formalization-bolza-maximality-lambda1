/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeForms
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.IntegerMatrix
import Mathlib.Tactic.FieldSimp

/-! Comparison with the two stored matrices and the mean and error bounds.
The normalized integer rows enter through explicit hypotheses. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Compare
open scoped BigOperators

open Model IntegerMatrix NodeForms

variable {ξ : Fin 3 → ℝ}

/-- The normalized difference check reads the degree-zero coefficient and
adds the higher-degree magnitude bounds and the remainder. -/
theorem df_of_normalized {t : List ℤ} {N : ℤ} {b r : ℕ} {F : ℝ}
    {ns : List ℕ} {ls : List ℝ} (hLayers : Bd ns ls)
    (hResidual : |2 ^ 40 * (qv ξ t / 2 ^ 40 - F) - ((N : ℝ) + ls.sum)| ≤ (r : ℝ))
    (hBudget : ns.sum + r ≤ b) :
    |qv ξ t - 2 ^ 40 * F - N| ≤ (b : ℝ) := by
  have hSum := hLayers.sum
  have hBudgetR : (ns.sum : ℝ) + r ≤ b := by exact_mod_cast hBudget
  have hs : (2 : ℝ) ^ 40 * (qv ξ t / 2 ^ 40 - F) = qv ξ t - 2 ^ 40 * F := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [hs, abs_le] at hResidual
  rw [abs_le] at hSum ⊢
  exact ⟨by linarith [hSum.1, hResidual.1], by linarith [hSum.2, hResidual.2]⟩

/-- integer data of the comparison: stored rows `tP`, `tQ` (lower triangles), `tH` in units `2^-40`; constants `N`; certificates `G`; bounds `b`, `η`, `u`, room `ρ` -/
structure Dat4 where
  (tP tQ : List (List (List ℤ)))
  tH : List (List ℤ)
  (NP NQ : List (List ℤ))
  NH : List ℤ
  (GP GQ : List (List ℤ))
  (K b η u : ℕ)
  ρ : ℤ
def mat (o : ℕ) (t : List (List ℤ)) {n : ℕ} (i j : Fin n) : ℤ := lk 0 o t (o + i) (o + j)
def mG (t : List (List ℤ)) {n : ℕ} (i j : Fin n) : ℤ := (t.getD i []).getD j 0

/-- Scalar and Gram certificate fields of the comparison data `Dat4`. -/
structure TableBounds (D : Dat4) (u : ℕ) : Prop where
  Hη : ∀ k < 5, (D.NH.getD k 0).natAbs + D.b ≤ D.η
  U : u ≤ D.u
  cP : Cert (n := 5) D.K D.b D.ρ (mat 0 D.NP) (mG D.GP)
  cQ : Cert (n := 3) D.K D.b D.ρ (mat 5 D.NQ) (mG D.GQ)

/-- The residual bounds obtained by `ckLL_ok` and `ckL_ok`, in the stored row order. -/
structure EntryBounds (D : Dat4) (ξ : Fin 3 → ℝ) (l : List Qn) : Prop where
  P : ∀ i j : Fin 5, j ≤ i →
    |qv ξ (lk [] 0 D.tP (0 + i) (0 + j)) - 2 ^ 40 * tΦ l (0 + i) (0 + j) -
      lk 0 0 D.NP (0 + i) (0 + j)| ≤ (D.b : ℝ)
  Q : ∀ i j : Fin 3, j ≤ i →
    |qv ξ (lk [] 5 D.tQ (5 + i) (5 + j)) - 2 ^ 40 * tΦ l (5 + i) (5 + j) -
      lk 0 5 D.NQ (5 + i) (5 + j)| ≤ (D.b : ℝ)
  H : ∀ k < 5, |qv ξ (D.tH.getD k []) - 2 ^ 40 * tφ l k - D.NH.getD k 0| ≤ (D.b : ℝ)

/-- the matrix of the stored rows at `ξ` -/
noncomputable def pol (ξ : Fin 3 → ℝ) (o : ℕ) (t : List (List (List ℤ))) (i j : ℕ) : ℝ := qv ξ (lk [] o t (o + i) (o + j)) / 2 ^ 40
theorem block_mat {D : Dat4} {o n : ℕ} {t : List (List (List ℤ))} {N G : List (List ℤ)} (hc : Cert (n := n) D.K D.b D.ρ (mat o N) (mG G)) {l : List Qn}
    (h : ∀ i j : Fin n, j ≤ i → |qv ξ (lk [] o t (o + i) (o + j)) - 2 ^ 40 * tΦ l (o + i) (o + j) - lk 0 o N (o + i) (o + j)| ≤ (D.b : ℝ)) (y : Fin n → ℝ) :
    ∑ i, ∑ j, y i * y j * tΦ l (o + i) (o + j) ≤ ∑ i, ∑ j, y i * y j * pol ξ o t i j - D.ρ / 2 ^ 40 * ∑ i, y i ^ 2 := by
  have k := hc.psd (D := fun i j => qv ξ (lk [] o t (o + i) (o + j)) - 2 ^ 40 * tΦ l (o + i) (o + j)) (fun i j => by
    rcases le_total j i with u | u
    · exact h i j u
    · have := h j i u; rwa [lk_symm, tΦ_symm, lk_symm (0 : ℤ)] at this) y
  have e : ∑ i, ∑ j, y i * y j * (qv ξ (lk [] o t (o + i) (o + j)) - 2 ^ 40 * tΦ l (o + i) (o + j)) = 2 ^ 40 * (∑ i, ∑ j, y i * y j * pol ξ o t i j - ∑ i, ∑ j, y i * y j * tΦ l (o + i) (o + j)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pol]; field_simp
  rw [e] at k
  have : (D.ρ : ℝ) / 2 ^ 40 * ∑ i, y i ^ 2 = (D.ρ * ∑ i, y i ^ 2) / 2 ^ 40 := by ring
  rw [this, le_sub_comm, div_le_iff₀ (by positivity)]; linarith

private theorem mean_le {l : List Qn} {D : Dat4} {u : ℕ} (h : EntryBounds D ξ l)
    (hD : TableBounds D u) (k : ℕ) (hk : k < 5) :
    |tφ l k - qv ξ (D.tH.getD k []) / 2 ^ 40| ≤ (D.η : ℝ) / 2 ^ 40 := by
  have a := h.H k hk
  have b : (((D.NH.getD k 0).natAbs : ℕ) : ℝ) + D.b ≤ D.η := by
    exact_mod_cast hD.Hη k hk
  rw [Nat.cast_natAbs, Int.cast_abs] at b
  generalize D.NH.getD k 0 = N at a b
  rw [show tφ l k - qv ξ (D.tH.getD k []) / 2 ^ 40 =
    -(qv ξ (D.tH.getD k []) - 2 ^ 40 * tφ l k) / 2 ^ 40 by field_simp; ring,
    abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 ^ 40 by positivity)]
  gcongr
  have habs := abs_add_le (qv ξ (D.tH.getD k []) - 2 ^ 40 * tφ l k - (N : ℝ)) (N : ℝ)
  rw [sub_add_cancel] at habs
  linarith

/-- The conclusion of the finite rule comparison. The even inequality is
uniform in the shift `c`. The odd block uses shift zero. -/
def RuleBound (D : Dat4) (ξ : Fin 3 → ℝ) (n : List ((ℝ × ℝ × ℝ × ℝ) × Nf)) : Prop :=
  ∃ l : List Qn, l.map Prod.fst = n ∧ (∀ q ∈ l, q.2.ok q.1.1) ∧
    tU l ≤ (D.u : ℝ) / 2 ^ 100 ∧
    (∀ k < 5, |tφ l k - qv ξ (D.tH.getD k []) / 2 ^ 40| ≤ (D.η : ℝ) / 2 ^ 40) ∧
    (∀ (y : Fin 5 → ℝ) (c : ℝ), (n.map (form 0 y c)).sum ≤
      ∑ i, ∑ j, y i * y j * pol ξ 0 D.tP i j - D.ρ / 2 ^ 40 * ∑ i, y i ^ 2 +
      2 * (383818 / 100000) * c * ∑ i, y i * tφ l i -
      383818 / 100000 * c ^ 2 * ((n.map fun q => q.2.W * q.1.2.2.2).sum - 2 * tU l)) ∧
    ∀ y : Fin 3 → ℝ, (n.map (form 5 y 0)).sum ≤
      ∑ i, ∑ j, y i * y j * pol ξ 5 D.tQ i j - D.ρ / 2 ^ 40 * ∑ i, y i ^ 2

/-- The algebraic comparison with the stored rows after model evaluation. -/
theorem trial_block {l : List Qn} {D : Dat4} {u : ℕ}
    (hNodes : ∀ q ∈ l, q.2.ok q.1.1 ∧ 0 ≤ q.1.2.W)
    (hU : tU l ≤ (u : ℝ) / 2 ^ 100) (hEntries : EntryBounds D ξ l) (hD : TableBounds D u) :
    RuleBound D ξ (l.map Prod.fst) := by
  have hBudget : (u : ℝ) / 2 ^ 100 ≤ (D.u : ℝ) / 2 ^ 100 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hD.U) (by positivity)
  refine ⟨l, rfl, fun q hq => (hNodes q hq).1, hU.trans hBudget,
    fun k hk => mean_le hEntries hD k hk, ?_, ?_⟩
  · intro y c
    have f := forms_le hNodes 0 y c
    have g := block_mat (ξ := ξ) (t := D.tP) hD.cP hEntries.P y
    simp only [zero_add] at f g ⊢
    linarith only [f, g]
  · intro y
    have f := forms_le hNodes 5 y 0
    have g := block_mat (ξ := ξ) (t := D.tQ) hD.cQ hEntries.Q y
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero] at f
    exact f.trans g

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Compare
