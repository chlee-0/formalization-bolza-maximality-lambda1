/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedBlock
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule

/-! Connect the packed residual checks to the physical trial comparison. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidual

open LengthTaylor
open Model (Nf lk)
open Compare (Dat4)

variable {ξ : Fin 3 → ℝ}

/-- `t - p` (units `2^-40`) has the constant coefficient `N`; its other terms are at most `b` -/
def df (t : List Int) (p : Mo) (N : Int) (b : Nat) : Bool :=
  norm 0 (((tgt t).tr 3).sub p) fun d => bif decide (hd d.a = N) then Nat.ble (sumN (d.n.drop 1) + d.r) b else false
theorem df_ok (hξ : ∀ i, |ξ i| ≤ 1) {t : List ℤ} {p : Mo} {N : ℤ} {b : ℕ} {F : ℝ} (h : S2 ξ (2 ^ 40) p F) (hc : df t p N b = true) : |qv ξ t - 2 ^ 40 * F - N| ≤ (b : ℝ) := by
  have ht : M ξ 2 ((tgt t).tr 3) (qv ξ t / 2 ^ 40) := ⟨(tgt_ok t).1.tr hξ 3, by simp [Mo.tr, (tgt_ok (ξ := ξ) t).2]⟩
  have hp : M ξ 2 p F := h
  obtain ⟨d, hc, ⟨l, a, b'⟩, le⟩ := n0_ok hξ (ht.sub hξ hp) hc
  obtain ⟨da, dn, dr⟩ := d
  dsimp only at a b' hc le
  cases a with
  | nil => simp at le
  | @cons _ A n x a n l u r =>
    obtain rfl := u.const
    have w := (r.bd hξ).sum
    by_cases e : A = N
    · subst e
      simp only [hd, decide_true, Bool.cond_true, List.drop_succ_cons, List.drop_zero, sumN_eq] at hc
      have hc' : ((n.sum : ℕ) : ℝ) + dr ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true hc
      rw [List.sum_cons] at b'
      have k : (2 : ℝ) ^ 40 * (qv ξ t / 2 ^ 40 - F) = qv ξ t - 2 ^ 40 * F := by field_simp
      rw [k] at b'
      rw [abs_le] at *; constructor <;> linarith [b'.1, b'.2, w.1, w.2]
    · simp [hd, e] at hc
def ckL (T : Nat → List Int) (N : Nat → Int) (b : Nat) : List Mo → List Nat → Bool
  | p :: os, k :: js => bif df (T k) p (N k) b then ckL T N b os js else false
  | [], [] => true
  | _, _ => false
def ckLL (T : Nat → Nat → List Int) (N : Nat → Nat → Int) (b : Nat) (K : Nat → List Nat) : List (List Mo) → List Nat → Bool
  | p :: os, i :: is => bif ckL (T i) (N i) b p (K i) then ckLL T N b K os is else false
  | [], [] => true
  | _, _ => false
theorem ckL_ok (hξ : ∀ i, |ξ i| ≤ 1) {T : ℕ → List ℤ} {N : ℕ → ℤ} {b : ℕ} {φ : ℕ → ℝ} {os : List Mo} {js : List ℕ} (h : List.Forall₂ (fun o k => S2 ξ (2 ^ 40) o (φ k)) os js) (hc : ckL T N b os js = true) : ∀ k ∈ js, |qv ξ (T k) - 2 ^ 40 * φ k - N k| ≤ (b : ℝ) := by
  induction h with
  | nil => simp
  | @cons p k os js u _ ih =>
    rw [ckL] at hc
    cases e : df (T k) p (N k) b with
    | false => rw [e, Bool.cond_false] at hc; exact absurd hc (by simp)
    | true => rw [e, Bool.cond_true] at hc; exact List.forall_mem_cons.2 ⟨df_ok hξ u e, ih hc⟩
theorem ckLL_ok (hξ : ∀ i, |ξ i| ≤ 1) {T : ℕ → ℕ → List ℤ} {N : ℕ → ℕ → ℤ} {b : ℕ} {K : ℕ → List ℕ} {Φ : ℕ → ℕ → ℝ} {os : List (List Mo)} {is : List ℕ} (h : Blk ξ (2 ^ 40) K is os Φ) (hc : ckLL T N b K os is = true) :
    ∀ i ∈ is, ∀ k ∈ K i, |qv ξ (T i k) - 2 ^ 40 * Φ i k - N i k| ≤ (b : ℝ) := by
  unfold Blk at h
  induction h with
  | nil => simp
  | @cons p i os is u _ ih =>
    rw [ckLL] at hc
    cases e : ckL (T i) (N i) b p (K i) with
    | false => rw [e, Bool.cond_false] at hc; exact absurd hc (by simp)
    | true => rw [e, Bool.cond_true] at hc; exact List.forall_mem_cons.2 ⟨ckL_ok hξ u e, ih hc⟩

/-- The three lists of residual checks in their stored order. -/
def checkEntries (D : Dat4) (a : Ac) : Bool :=
  (ckLL (lk [] 0 D.tP) (lk 0 0 D.NP) D.b Kev a.P ev5 &&
    ckLL (lk [] 5 D.tQ) (lk 0 5 D.NQ) D.b Kod a.Q od3) &&
    ckL (fun k => D.tH.getD k []) (fun k => D.NH.getD k 0) D.b a.h ev5

/-- Accepted packed residuals supply the entrywise comparison and the
error-sum bound on the same list of physical rule nodes. -/
theorem evaluatedBlock_of_res (hξ : ∀ i, |ξ i| ≤ 1)
    {a : Ac} {D : Dat4} {n : List ((ℝ × ℝ × ℝ × ℝ) × Nf)}
    (hRes : Res ξ a n) (hCheck : checkEntries D a = true) :
    Rule.EvaluatedBlock D ξ a.U n := by
  obtain ⟨l, hl, hmodel, hsum⟩ := hRes
  simp only [checkEntries, Bool.and_eq_true] at hCheck
  have hP := ckLL_ok hξ hsum.P hCheck.1.1
  have hQ := ckLL_ok hξ hsum.Q hCheck.1.2
  have hH := ckL_ok hξ hsum.h hCheck.2
  refine ⟨l, hl, hmodel, hsum.U, ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    have hi := i.isLt
    have hji : j.val ≤ i.val := hij
    exact hP _ (by simp only [ev5, List.mem_cons, List.not_mem_nil, or_false]; omega)
      _ (by simp only [Kev, List.mem_range]; omega)
  · intro i j hij
    have hi := i.isLt
    have hji : j.val ≤ i.val := hij
    exact hQ _ (by simp only [od3, List.mem_cons, List.not_mem_nil, or_false]; omega)
      _ (by simp only [Kod, List.mem_range'_1]; omega)
  · intro k hk
    exact hH k (by simp only [ev5, List.mem_cons, List.not_mem_nil, or_false]; omega)

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidual

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidual.evaluatedBlock_of_res
