/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseRadicands

/-! Principal square roots in the complex forward chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseRoots

open Complex Set
open ThinPartEllipseDomain (ellipse)

private theorem root_analyticOnNhd {S : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f S) (hPos : ∀ z ∈ S, 0 < (f z).re) :
    AnalyticOnNhd ℂ (fun z => f z ^ (2⁻¹ : ℂ)) S := by
  intro z hz
  have hSlit : f z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hPos z hz))
  exact (hf z hz).cpow analyticAt_const hSlit

theorem q_slice_root {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (fun q : ℂ => (1 + q ^ 4 * (1 + (t : ℂ) ^ 2)) ^ (2⁻¹ : ℂ)) (ellipse 0 1 2) := by
  apply root_analyticOnNhd
  · intro z hz
    fun_prop
  · intro z hz
    exact (by norm_num : (0 : ℝ) < 175 / 256).trans_le (KYNativeZEllipseRadicands.q_slice_radicand hz ht)

theorem t_slice_root (q : ℝ) :
    AnalyticOnNhd ℂ (fun t : ℂ => (1 + (q : ℂ) ^ 4 * (1 + t ^ 2)) ^ (2⁻¹ : ℂ)) (ellipse 0 1 3) := by
  apply root_analyticOnNhd
  · intro z hz
    fun_prop
  · intro z hz
    exact zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q hz)

theorem t_slice_linear_roots :
    AnalyticOnNhd ℂ (fun t : ℂ => (1 + I * t) ^ (2⁻¹ : ℂ)) (ellipse 0 1 3) ∧
      AnalyticOnNhd ℂ (fun t : ℂ => (1 - I * t) ^ (2⁻¹ : ℂ)) (ellipse 0 1 3) := by
  constructor
  · apply root_analyticOnNhd
    · intro z hz
      fun_prop
    · intro z hz
      exact (KYNativeZEllipseRadicands.t_slice_root_args hz).1
  · apply root_analyticOnNhd
    · intro z hz
      fun_prop
    · intro z hz
      exact (KYNativeZEllipseRadicands.t_slice_root_args hz).2

end Bolza.KYBall.KYNativeZEllipseRoots

#print axioms Bolza.KYBall.KYNativeZEllipseRoots.q_slice_root
#print axioms Bolza.KYBall.KYNativeZEllipseRoots.t_slice_root
#print axioms Bolza.KYBall.KYNativeZEllipseRoots.t_slice_linear_roots
