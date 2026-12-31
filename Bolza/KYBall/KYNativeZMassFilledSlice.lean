/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassComplexReflection
import Bolza.KYBall.KYNativeZFrontierReflection
import Bolza.KYBall.KYNativeZEllipseRadicands
import Bolza.ThinPartEllipseCorrection

/-! Reflect the upper mass frontier bounds and apply the filled-ellipse maximum principle. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassFilledSlice

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (ellipse_closed frontier_bound)
open KYNativeZEllipseDisk (radicand branchC)
open KYNativeZMassComplex (massC)
open KYNativeZMassComplexReflection (mass_conj)
open KYNativeZFrontierReflection (conj_mem_frontier)

private theorem filled_of_upper {F : ℂ → ℂ} {r M : ℝ} (hr : 1 < r)
    (hF : AnalyticOnNhd ℂ F (ellipse 0 1 r))
    (hUpper : ∀ z ∈ frontier (ellipse 0 1 r), 0 ≤ z.im → ‖F z‖ ≤ M)
    (hConj : ∀ z ∈ frontier (ellipse 0 1 r), 0 ≤ z.im → F (conj z) = conj (F z)) :
    ∀ z ∈ ellipse 0 1 r, ‖F z‖ ≤ M := by
  apply frontier_bound F 0 1 r M zero_lt_one hr hF
  intro z hz
  by_cases h : 0 ≤ z.im
  · exact hUpper z hz h
  · have hz' := conj_mem_frontier hr hz
    have h' : 0 ≤ (conj z).im := by rw [conj_im]; exact neg_nonneg.mpr (le_of_not_ge h)
    have he := hConj (conj z) hz' h'
    rw [conj_conj] at he
    rw [he, norm_conj]
    exact hUpper (conj z) hz' h'

theorem q_slice {c t M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hAnalytic : AnalyticOnNhd ℂ (fun q => massC c q t) (ellipse 0 1 2))
    (hEuler : ∀ q ∈ frontier (ellipse 0 1 2), 0 ≤ q.im →
      (branchC q t ^ 4).re < 1 ∧ (branchC q (- (t : ℂ)) ^ 4).re < 1)
    (hMass : ∀ q ∈ frontier (ellipse 0 1 2), 0 ≤ q.im → ‖massC c q t‖ ≤ M) :
    ∀ q ∈ ellipse 0 1 2, ‖massC c q t‖ ≤ M := by
  apply filled_of_upper (by norm_num) hAnalytic hMass
  intro q hq hIm
  have hqFilled : q ∈ ellipse 0 1 2 := by
    rw [← (ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hq
  have hRad : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le
      (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)
  have hPlus : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hMinus : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  obtain ⟨hW,hWs⟩ := hEuler q hq hIm
  simpa only [conj_ofReal] using mass_conj c hRad hPlus hMinus hW hWs

theorem t_slice {c q M : ℝ}
    (hAnalytic : AnalyticOnNhd ℂ (fun t => massC c q t) (ellipse 0 1 3))
    (hEuler : ∀ t ∈ frontier (ellipse 0 1 3), 0 ≤ t.im →
      (branchC q t ^ 4).re < 1 ∧ (branchC q (-t) ^ 4).re < 1)
    (hMass : ∀ t ∈ frontier (ellipse 0 1 3), 0 ≤ t.im → ‖massC c q t‖ ≤ M) :
    ∀ t ∈ ellipse 0 1 3, ‖massC c q t‖ ≤ M := by
  apply filled_of_upper (by norm_num) hAnalytic hMass
  intro t ht hIm
  have htFilled : t ∈ ellipse 0 1 3 := by
    rw [← (ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure ht
  have hRad : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q htFilled)
  obtain ⟨hPlus,hMinus⟩ := KYNativeZEllipseRadicands.t_slice_root_args htFilled
  obtain ⟨hW,hWs⟩ := hEuler t ht hIm
  simpa only [conj_ofReal] using mass_conj c hRad hPlus hMinus hW hWs

end Bolza.KYBall.KYNativeZMassFilledSlice

#print axioms Bolza.KYBall.KYNativeZMassFilledSlice.q_slice
#print axioms Bolza.KYBall.KYNativeZMassFilledSlice.t_slice
