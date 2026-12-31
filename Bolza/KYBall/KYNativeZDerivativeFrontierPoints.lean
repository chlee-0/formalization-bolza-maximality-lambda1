/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeSheet
import Bolza.KYBall.KYNativeZFrontierColumnPhases
import Bolza.KYBall.KYNativeZFrontierMassBound
import Bolza.KYBall.KYNativeZFrontierReflectedCaps

/-! The actual upper cells and conjugate lower arcs supply the derivative-sheet point. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeFrontierPoints

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseArc (upper_frontier_arc)
open KYNativeZEllipseDisk (radicand diskC branchC)
open KYNativeZEllipseConjugation (disk_partner)
open KYNativeZFrontierReflection (conj_mem_frontier)
open KYNativeZFrontierJetCheck (Limits check qPlus qMinus tLower tUpper)
open KYNativeZFrontierReadout (Caps)
open KYNativeZFrontierMassBound (LimitsNonnegative)
open KYNativeZDerivativeSheet (Point Ratios)
open KYNativeZDerivativeRows (columnX columnY translatePhase turn_norm)
open KYNativeZMassComplex (turnPartner turn_partner)
open KYNativeZSliceArithmetic (checks tableXY tableZ Sheet)
open S33PsiRoundedComplex (ComplexBox)
open private turn from Bolza.KYBall.KYNativeZMassSum
open private caps_of_cell from Bolza.KYBall.KYNativeZFrontierReadout
open private caps_conj from Bolza.KYBall.KYNativeZFrontierReflectedCaps
open private qPlus_limits qMinus_limits tLower_limits tUpper_limits from Bolza.KYBall.KYNativeZFrontierMassBound

structure PointCaps (L : Limits) (c : ℝ) (q t : ℂ) : Prop where
  point : Point L (diskC c q t) (diskC c q (-t))
  caps : Caps L c q t

set_option maxHeartbeats 1500000 in
theorem point_caps_of_cell {L : Limits} {c : ℝ} {q t : ℂ} {S : Sheet} {M : Fin 9 → ℚ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hLim : LimitsNonnegative L) (hProd : 0 ≤ L.product)
    (hSheet : (checks tableXY tableZ L S M).all id = true)
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T L = true) :
    PointCaps L c q t := by
  have hCaps := caps_of_cell hc hLim.euler hLim.euler_lt_one hProd hLim.density hRad hCell
  obtain ⟨Q, T, hq, ht, hCheck⟩ := hCell
  have hScale := KYNativeZFrontierProductSound.scale_contains hc
  have hCol := KYNativeZFrontierCellColumns.columns_of_check hScale hCheck
    hLim.euler hLim.euler_lt_one hLim.middle hLim.first hLim.second hq ht hRad
  obtain ⟨hP, hPs⟩ := KYNativeZFrontierColumnPhases.phases_of_check hScale hCheck
    hLim.euler hLim.euler_lt_one hLim.first hLim.second hq ht hRad
  let z := diskC c q t
  let w := diskC c q (-t)
  have ht₁ : ‖turn (1 : ℂ)‖ = 1 := by rw [turn_norm, norm_one]
  have ht₂ : ‖turnPartner (1 : ℂ)‖ = 1 := by
    simpa only [map_one, norm_conj, ht₁] using congrArg norm (turn_partner (1 : ℂ))
  have hR : Ratios L z w := by
    refine ⟨hP.phase, hP.partner, ?_, ?_⟩
    · have h : ‖turn 1 * translatePhase (turn z) (turnPartner w)‖ ≤ (L.yAxis.ratio : ℝ) :=
        hPs.phase
      rwa [norm_mul, ht₁, one_mul] at h
    · have h : ‖turnPartner 1 * translatePhase (turnPartner w) (turn z)‖ ≤ (L.yAxis.ratio : ℝ) :=
        hPs.partner
      rwa [norm_mul, ht₂, one_mul] at h
  exact ⟨KYNativeZDerivativeSheet.point_of_columns hSheet hCol hR hCaps.product, hCaps⟩

private theorem conjugate {L : Limits} {c : ℝ} {q t : ℂ}
    (h : PointCaps L c q t) (hE : (L.euler : ℝ) < 1)
    (hRad : 0 < (radicand q t).re) (hPlus : 0 < (1 + I * t).re)
    (hMinus : 0 < (1 - I * t).re) : PointCaps L c (conj q) (conj t) := by
  have hRad' : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hRad
  have hMinus' : 0 < (1 + I * -t).re := by simpa only [mul_neg, ← sub_eq_add_neg] using hMinus
  have hW := (re_le_norm _).trans_lt (h.caps.argument.trans_lt hE)
  have hWs := (re_le_norm _).trans_lt (h.caps.partnerArgument.trans_lt hE)
  have hDisk : diskC c (conj q) (conj t) = conj (diskC c q (-t)) := by
    simpa only [map_neg, neg_neg] using disk_partner c (q := q) (t := -t) hRad' hMinus' hWs
  exact ⟨by rw [hDisk, disk_partner c hRad hPlus hW]; exact h.point.reflect,
    caps_conj h.caps hE hRad hPlus hMinus⟩

private theorem q_rad {q : ℂ} {t : ℝ} (hq : q ∈ frontier (ellipse 0 1 2))
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (radicand q t).re := by
  have hqFilled : q ∈ ellipse 0 1 2 := by
    rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hq
  exact (by norm_num : (0 : ℝ) < 175 / 256).trans_le
    (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)

private theorem t_filled {t : ℂ} (ht : t ∈ frontier (ellipse 0 1 3)) : t ∈ ellipse 0 1 3 := by
  rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
  exact frontier_subset_closure ht

private theorem q_upper {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) (hIm : 0 ≤ q.im) :
    PointCaps qPlus c q t ∨ PointCaps qMinus c q t := by
  have hRad := q_rad hq ht
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 2) hq hIm
  cases side
  · exact Or.inr (point_caps_of_cell hc qMinus_limits (by norm_num [qMinus])
      KYNativeZSliceArithmetic.leftQ_checks hRad (KYNativeZFrontierNegativeQ.checked_upper_arc hu ht))
  · exact Or.inl (point_caps_of_cell hc qPlus_limits (by norm_num [qPlus])
      KYNativeZSliceArithmetic.rightQ_checks hRad (KYNativeZFrontierPositiveQ.checked_upper_arc hu ht))

private theorem t_upper {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) (hIm : 0 ≤ t.im) :
    PointCaps (if q ≤ 1 / 2 then tLower else tUpper) c q t := by
  have hRad := zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q (t_filled ht))
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 3) ht hIm
  by_cases h : q ≤ 1 / 2
  · rw [if_pos h]
    exact point_caps_of_cell hc tLower_limits (by norm_num [tLower])
      KYNativeZSliceArithmetic.leftT_checks hRad
      (KYNativeZFrontierLowerT.checked_upper_arc side hu ⟨hq.1, h⟩)
  · rw [if_neg h]
    exact point_caps_of_cell hc tUpper_limits (by norm_num [tUpper])
      KYNativeZSliceArithmetic.rightT_checks hRad
      (KYNativeZFrontierUpperT.checked_upper_arc side hu ⟨le_of_not_ge h, hq.2⟩)

theorem q_frontier_points {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) :
    PointCaps qPlus c q t ∨ PointCaps qMinus c q t := by
  by_cases hIm : 0 ≤ q.im
  · exact q_upper hc ht hq hIm
  have hqConj := conj_mem_frontier (by norm_num : (1 : ℝ) < 2) hq
  have hRad := q_rad hqConj ht
  have hPlus : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hMinus : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  rcases q_upper hc ht hqConj (by simpa using le_of_not_ge hIm) with h | h
  · have hReflection := conjugate h (by norm_num [qPlus]) hRad hPlus hMinus
    exact Or.inl (by simpa only [conj_conj, conj_ofReal] using hReflection)
  · have hReflection := conjugate h (by norm_num [qMinus]) hRad hPlus hMinus
    exact Or.inr (by simpa only [conj_conj, conj_ofReal] using hReflection)

theorem t_frontier_points {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) :
    PointCaps (if q ≤ 1 / 2 then tLower else tUpper) c q t := by
  by_cases hIm : 0 ≤ t.im
  · exact t_upper hc hq ht hIm
  have htConj := conj_mem_frontier (by norm_num : (1 : ℝ) < 3) ht
  have hRad := zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q (t_filled htConj))
  obtain ⟨hPlus, hMinus⟩ := KYNativeZEllipseRadicands.t_slice_root_args (t_filled htConj)
  have h := t_upper hc hq htConj (by simpa using le_of_not_ge hIm)
  have hEuler : ((if q ≤ 1 / 2 then tLower else tUpper : Limits).euler : ℝ) < 1 := by
    split_ifs <;> norm_num [tLower, tUpper]
  simpa only [conj_conj, conj_ofReal] using conjugate h hEuler hRad hPlus hMinus

end Bolza.KYBall.KYNativeZDerivativeFrontierPoints

#print axioms Bolza.KYBall.KYNativeZDerivativeFrontierPoints.point_caps_of_cell
#print axioms Bolza.KYBall.KYNativeZDerivativeFrontierPoints.q_frontier_points
#print axioms Bolza.KYBall.KYNativeZDerivativeFrontierPoints.t_frontier_points
