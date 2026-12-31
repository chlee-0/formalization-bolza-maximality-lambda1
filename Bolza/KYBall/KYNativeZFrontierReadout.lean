/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierDensityBound
import Bolza.KYBall.KYNativeZFrontierPositiveQ
import Bolza.KYBall.KYNativeZFrontierNegativeQ
import Bolza.KYBall.KYNativeZFrontierLowerT
import Bolza.KYBall.KYNativeZFrontierUpperT
import Bolza.KYBall.KYNativeZEllipseRadicands
import Bolza.ThinPartEllipseCorrection

/-! Read the Euler, disk product and density caps on the upper frontier of each KY slice. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierReadout

open Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseDisk (branchC diskC radicand)
open KYNativeZEllipseDensity (densityC)
open KYNativeZEllipseArc (upper_frontier_arc)
open KYNativeZFrontierJetCheck (Limits check qPlus qMinus tLower tUpper)
open S33PsiRoundedComplex (ComplexBox)

structure Caps (L : Limits) (c : ℝ) (q t : ℂ) : Prop where
  argument : ‖branchC q t ^ 4‖ ≤ (L.euler : ℝ)
  partnerArgument : ‖branchC q (-t) ^ 4‖ ≤ (L.euler : ℝ)
  product : ‖diskC c q t * diskC c q (-t)‖ ≤ (L.product : ℝ)
  density : ‖densityC c q t‖ ≤ (L.density : ℝ)

private theorem caps_of_cell {L : Limits} {c : ℝ} {q t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hEuler : 0 ≤ L.euler) (hEulerOne : L.euler < 1) (hProduct : 0 ≤ L.product)
    (hDensity : 0 ≤ L.density) (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T L = true) :
    Caps L c q t := by
  obtain ⟨Q, T, hq, ht, hCheck⟩ := hCell
  have hScale := KYNativeZFrontierProductSound.scale_contains hc
  obtain ⟨hArg, hPartner⟩ := KYNativeZFrontierArgumentSound.argument_bounds hCheck hEuler hq ht
  exact ⟨hArg, hPartner,
    KYNativeZFrontierProductSound.product_bound hScale hCheck hEuler hEulerOne hProduct hq ht hRad,
    KYNativeZFrontierDensityBound.density_bound hScale hCheck hEuler hEulerOne hDensity hq ht hRad⟩

theorem q_slice {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) (hIm : 0 ≤ q.im) :
    Caps qPlus c q t ∨ Caps qMinus c q t := by
  have hqFilled : q ∈ ellipse 0 1 2 := by
    rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hq
  have hRad : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le
      (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 2) hq hIm
  cases side
  · exact Or.inr (caps_of_cell hc (by norm_num [qMinus]) (by norm_num [qMinus])
      (by norm_num [qMinus]) (by norm_num [qMinus]) hRad
      (KYNativeZFrontierNegativeQ.checked_upper_arc hu ht))
  · exact Or.inl (caps_of_cell hc (by norm_num [qPlus]) (by norm_num [qPlus])
      (by norm_num [qPlus]) (by norm_num [qPlus]) hRad
      (KYNativeZFrontierPositiveQ.checked_upper_arc hu ht))

theorem t_slice {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) (hIm : 0 ≤ t.im) :
    Caps (if q ≤ 1 / 2 then tLower else tUpper) c q t := by
  have htFilled : t ∈ ellipse 0 1 3 := by
    rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure ht
  have hRad : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q htFilled)
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 3) ht hIm
  by_cases h : q ≤ 1 / 2
  · rw [if_pos h]
    exact caps_of_cell hc (by norm_num [tLower]) (by norm_num [tLower])
      (by norm_num [tLower]) (by norm_num [tLower]) hRad
      (KYNativeZFrontierLowerT.checked_upper_arc side hu ⟨hq.1, h⟩)
  · rw [if_neg h]
    exact caps_of_cell hc (by norm_num [tUpper]) (by norm_num [tUpper])
      (by norm_num [tUpper]) (by norm_num [tUpper]) hRad
      (KYNativeZFrontierUpperT.checked_upper_arc side hu ⟨le_of_not_ge h, hq.2⟩)

end Bolza.KYBall.KYNativeZFrontierReadout

#print axioms Bolza.KYBall.KYNativeZFrontierReadout.q_slice
#print axioms Bolza.KYBall.KYNativeZFrontierReadout.t_slice
