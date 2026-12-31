/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierReadout
import Bolza.KYBall.KYNativeZFrontierReflection
import Bolza.KYBall.KYNativeZEllipseConjugation

/-! Reflect the actual upper-frontier caps, exchanging the two disk factors. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierReflectedCaps

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (ellipse_closed)
open KYNativeZEllipseDisk (branchC diskC radicand)
open KYNativeZEllipseDensity (densityC)
open KYNativeZFrontierReadout (Caps)
open KYNativeZFrontierReflection (conj_mem_frontier)
open KYNativeZFrontierJetCheck (Limits qPlus qMinus tLower tUpper)
open KYNativeZEllipseConjugation (branch_partner disk_partner density_conj)

set_option maxHeartbeats 800000 in
private theorem caps_conj {L : Limits} {c : ℝ} {q t : ℂ}
    (h : Caps L c q t) (hE : (L.euler : ℝ) < 1)
    (hRad : 0 < (radicand q t).re) (hPlus : 0 < (1 + I * t).re)
    (hMinus : 0 < (1 - I * t).re) : Caps L c (conj q) (conj t) := by
  have hRad' : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hRad
  have hMinus' : 0 < (1 + I * -t).re := by simpa only [mul_neg, ← sub_eq_add_neg] using hMinus
  have hW : (branchC q t ^ 4).re < 1 :=
    (re_le_norm (branchC q t ^ 4)).trans_lt (h.argument.trans_lt hE)
  have hWs : (branchC q (-t) ^ 4).re < 1 :=
    (re_le_norm (branchC q (-t) ^ 4)).trans_lt (h.partnerArgument.trans_lt hE)
  have hBranch : branchC (conj q) (conj t) = conj (branchC q (-t)) := by
    simpa only [map_neg, neg_neg] using branch_partner (q := q) (t := -t) hRad'
  have hDisk : diskC c (conj q) (conj t) = conj (diskC c q (-t)) := by
    simpa only [map_neg, neg_neg] using disk_partner c (q := q) (t := -t) hRad' hMinus' hWs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hBranch, norm_pow, norm_conj] using h.partnerArgument
  · simpa only [branch_partner hRad, norm_pow, norm_conj] using h.argument
  · rw [hDisk, disk_partner c hRad hPlus hW, ← map_mul, norm_conj, mul_comm]
    exact h.product
  · rw [density_conj c hRad hPlus hMinus hW hWs, norm_conj]
    exact h.density

theorem q_slice {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) :
    Caps qPlus c q t ∨ Caps qMinus c q t := by
  by_cases hIm : 0 ≤ q.im
  · exact KYNativeZFrontierReadout.q_slice hc ht hq hIm
  have hqConj := conj_mem_frontier (by norm_num : (1 : ℝ) < 2) hq
  have hqFilled : conj q ∈ ellipse 0 1 2 := by
    rw [← (ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hqConj
  have hRad : 0 < (radicand (conj q) t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le
      (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)
  have hPlus : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hMinus : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  rcases KYNativeZFrontierReadout.q_slice hc ht hqConj (by simpa using le_of_not_ge hIm) with h | h
  · exact Or.inl (by
      simpa only [conj_conj, conj_ofReal] using
        caps_conj h (by norm_num [qPlus]) hRad hPlus hMinus)
  · exact Or.inr (by
      simpa only [conj_conj, conj_ofReal] using
        caps_conj h (by norm_num [qMinus]) hRad hPlus hMinus)

theorem t_slice {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) :
    Caps (if q ≤ 1 / 2 then tLower else tUpper) c q t := by
  by_cases hIm : 0 ≤ t.im
  · exact KYNativeZFrontierReadout.t_slice hc hq ht hIm
  have htConj := conj_mem_frontier (by norm_num : (1 : ℝ) < 3) ht
  have htFilled : conj t ∈ ellipse 0 1 3 := by
    rw [← (ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure htConj
  have hRad : 0 < (radicand q (conj t)).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q htFilled)
  obtain ⟨hPlus, hMinus⟩ := KYNativeZEllipseRadicands.t_slice_root_args htFilled
  have h := KYNativeZFrontierReadout.t_slice hc hq htConj (by simpa using le_of_not_ge hIm)
  have hEuler : ((if q ≤ 1 / 2 then tLower else tUpper : Limits).euler : ℝ) < 1 := by
    split_ifs <;> norm_num [tLower, tUpper]
  simpa only [conj_conj, conj_ofReal] using caps_conj h hEuler hRad hPlus hMinus

end Bolza.KYBall.KYNativeZFrontierReflectedCaps

#print axioms Bolza.KYBall.KYNativeZFrontierReflectedCaps.q_slice
#print axioms Bolza.KYBall.KYNativeZFrontierReflectedCaps.t_slice
