/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierReflectedCaps
import Bolza.KYBall.KYNativeZUpperFrontierMass
import Bolza.KYBall.KYNativeZMassSliceAnalytic
import Bolza.KYBall.KYNativeZMassSliceInput
import Bolza.KYBall.KYNativeZMassFilledSlice

/-! The checked mass extensions supply both slices of the real Gauss rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassSliceCertified

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (ellipse_closed)
open KYNativeZEllipseDisk (branchC diskC radicand)
open KYNativeZEllipseConjugation (disk_partner)
open KYNativeZFrontierReflection (conj_mem_frontier)
open KYNativeZMassComplex (massC)
open KYNativeZMassSum (massIntegrand)
open KYNativeZMassTrialCaps (Caps caps_conj_swap)
open KYNativeZQuadrature (Slice)
open KYNativeZSliceArithmetic (qBudget tBudget)

private theorem trial_conj {c X K Y : ℝ} {q t : ℂ}
    (hRad : 0 < (radicand q t).re)
    (hPlus : 0 < (1 + I * t).re) (hMinus : 0 < (1 - I * t).re)
    (hW : (branchC q t ^ 4).re < 1) (hWs : (branchC q (-t) ^ 4).re < 1)
    (h : Caps X K Y (diskC c q t) (diskC c q (-t))) :
    Caps X K Y (diskC c (conj q) (conj t)) (diskC c (conj q) (-conj t)) := by
  have hRad' : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hRad
  have hMinus' : 0 < (1 + I * -t).re := by simpa only [mul_neg, ← sub_eq_add_neg] using hMinus
  have hDisk : diskC c (conj q) (conj t) = conj (diskC c q (-t)) := by
    simpa only [map_neg, neg_neg] using disk_partner c hRad' hMinus' hWs
  rw [hDisk, disk_partner c hRad hPlus hW]
  exact caps_conj_swap h

private theorem q_branches {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) {q : ℂ} (hq : q ∈ frontier (ellipse 0 1 2)) :
    ‖branchC q t ^ 4‖ ≤ 31 / 100 ∧ ‖branchC q (-(t : ℂ)) ^ 4‖ ≤ 31 / 100 := by
  rcases KYNativeZFrontierReflectedCaps.q_slice hc ht hq with h | h
  · exact ⟨h.argument.trans (by norm_num [KYNativeZFrontierJetCheck.qPlus]),
      h.partnerArgument.trans (by norm_num [KYNativeZFrontierJetCheck.qPlus])⟩
  · exact ⟨h.argument.trans (by norm_num [KYNativeZFrontierJetCheck.qMinus]),
      h.partnerArgument.trans (by norm_num [KYNativeZFrontierJetCheck.qMinus])⟩

private theorem t_branches {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) {t : ℂ} (ht : t ∈ frontier (ellipse 0 1 3)) :
    ‖branchC q t ^ 4‖ ≤ 31 / 100 ∧ ‖branchC q (-t) ^ 4‖ ≤ 31 / 100 := by
  have h := KYNativeZFrontierReflectedCaps.t_slice hc hq ht
  have hLimit : ((if q ≤ 1 / 2 then KYNativeZFrontierJetCheck.tLower
      else KYNativeZFrontierJetCheck.tUpper).euler : ℝ) ≤ 31 / 100 := by
    split_ifs <;> norm_num [KYNativeZFrontierJetCheck.tLower, KYNativeZFrontierJetCheck.tUpper]
  exact ⟨h.argument.trans hLimit, h.partnerArgument.trans hLimit⟩

private theorem euler_guard {q t : ℂ}
    (h : ‖branchC q t ^ 4‖ ≤ 31 / 100 ∧ ‖branchC q (-t) ^ 4‖ ≤ 31 / 100) :
    (branchC q t ^ 4).re < 1 ∧ (branchC q (-t) ^ 4).re < 1 := by
  have hLimit : (31 / 100 : ℝ) < 1 := by norm_num
  exact ⟨(re_le_norm _).trans_lt (h.1.trans_lt hLimit),
    (re_le_norm _).trans_lt (h.2.trans_lt hLimit)⟩

private theorem q_trial {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) {q : ℂ} (hq : q ∈ frontier (ellipse 0 1 2)) :
    Caps (1 / 5) (49 / 50) (79 / 100) (diskC c q t) (diskC c q (-(t : ℂ))) := by
  by_cases hIm : 0 ≤ q.im
  · exact (KYNativeZUpperFrontierMass.q_slice hc ht hq hIm).2
  have hq' := conj_mem_frontier (by norm_num : (1 : ℝ) < 2) hq
  have hIm' : 0 ≤ (conj q).im := by rw [conj_im]; exact neg_nonneg.mpr (le_of_not_ge hIm)
  have hqFilled : conj q ∈ ellipse 0 1 2 := by
    rw [← (ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hq'
  have hRad : 0 < (radicand (conj q) t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le
      (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)
  have hPlus : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hMinus : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  obtain ⟨hW, hWs⟩ := euler_guard (q_branches hc ht hq')
  simpa only [conj_conj, conj_ofReal] using
    trial_conj hRad hPlus hMinus hW hWs (KYNativeZUpperFrontierMass.q_slice hc ht hq' hIm').2

private theorem t_trial {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) {t : ℂ} (ht : t ∈ frontier (ellipse 0 1 3)) :
    Caps (19 / 100) (49 / 50) (4 / 5) (diskC c q t) (diskC c q (-t)) := by
  by_cases hIm : 0 ≤ t.im
  · exact (KYNativeZUpperFrontierMass.t_slice hc hq ht hIm).2
  have ht' := conj_mem_frontier (by norm_num : (1 : ℝ) < 3) ht
  have hIm' : 0 ≤ (conj t).im := by rw [conj_im]; exact neg_nonneg.mpr (le_of_not_ge hIm)
  have htFilled : conj t ∈ ellipse 0 1 3 := by
    rw [← (ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure ht'
  have hRad : 0 < (radicand q (conj t)).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q htFilled)
  obtain ⟨hPlus, hMinus⟩ := KYNativeZEllipseRadicands.t_slice_root_args htFilled
  obtain ⟨hW, hWs⟩ := euler_guard (t_branches hc hq ht')
  simpa only [conj_conj, conj_ofReal] using
    trial_conj hRad hPlus hMinus hW hWs (KYNativeZUpperFrontierMass.t_slice hc hq ht' hIm').2

def q_slice {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) : Slice (fun q => massIntegrand c (q, t)) 2 3573 := by
  have hcLower : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
  have hAnalytic := KYNativeZMassSliceAnalytic.q_slice ((by norm_num : (0 : ℝ) < 3).trans_le hcLower) ht
    (fun _ hz => q_branches hc ht hz) (fun _ hz => q_trial hc ht hz)
  have hFilled := KYNativeZMassFilledSlice.q_slice ht hAnalytic
    (fun _ hz _ => euler_guard (q_branches hc ht hz))
    (fun _ hz hIm => (KYNativeZUpperFrontierMass.q_slice hc ht hz hIm).1)
  apply KYNativeZMassSliceInput.q_slice hcLower ht hAnalytic
  intro z hz
  have hz' : z ∈ ellipse 0 1 2 := by
    rw [← (ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hz
  simpa [qBudget] using hFilled z hz'

def t_slice {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) : Slice (fun t => massIntegrand c (q, t)) 3 352.5 := by
  have hcLower : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
  have hAnalytic := KYNativeZMassSliceAnalytic.t_slice ((by norm_num : (0 : ℝ) < 3).trans_le hcLower)
    (fun _ hz => t_branches hc hq hz) (fun _ hz => t_trial hc hq hz)
  have hFilled := KYNativeZMassFilledSlice.t_slice hAnalytic
    (fun _ hz _ => euler_guard (t_branches hc hq hz))
    (fun _ hz hIm => (KYNativeZUpperFrontierMass.t_slice hc hq hz hIm).1)
  apply KYNativeZMassSliceInput.t_slice hcLower hq hAnalytic
  intro z hz
  have hz' : z ∈ ellipse 0 1 3 := by
    rw [← (ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hz
  simpa [tBudget] using hFilled z hz'

end Bolza.KYBall.KYNativeZMassSliceCertified

#print axioms Bolza.KYBall.KYNativeZMassSliceCertified.q_slice
#print axioms Bolza.KYBall.KYNativeZMassSliceCertified.t_slice
