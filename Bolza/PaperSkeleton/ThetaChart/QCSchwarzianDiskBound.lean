/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYRatioSchwarzian
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCSchwarzianDiskBound

open Metric Set
open KYBall.KYRatioSchwarzian (schwarzian)

/-- On a holomorphic Schwarzian disk based at the identity, the uniform
Nehari bound improves by the modulus of the disk parameter. -/
theorem weighted_schwarzian_le (W : ℂ → ℂ → ℂ) (z : ℂ) (hz : z.im < 0)
    (hAnalytic : AnalyticOnNhd ℂ (fun t => schwarzian (W t) z) (ball 0 1))
    (hZero : schwarzian (W 0) z = 0)
    (hNehari : ∀ t : ℂ, ‖t‖ < 1 → (2 * z.im) ^ 2 * ‖schwarzian (W t) z‖ ≤ 6)
    (t : ℂ) (ht : ‖t‖ < 1) :
    z.im ^ 2 * ‖schwarzian (W t) z‖ ≤ (3 / 2 : ℝ) * ‖t‖ := by
  let c : ℝ := (2 / 3 : ℝ) * z.im ^ 2
  let g (s : ℂ) := (c : ℂ) * schwarzian (W s) z
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (sq_nonneg _)
  have hg : DifferentiableOn ℂ g (ball 0 1) := fun s hs =>
    ((analyticAt_const.mul (hAnalytic s hs)).differentiableAt).differentiableWithinAt
  have hMap : MapsTo g (ball (0 : ℂ) 1) (closedBall 0 1) := by
    intro s hs
    rw [mem_closedBall_zero_iff, show g s = (c : ℂ) * schwarzian (W s) z from rfl,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    have h := hNehari s (mem_ball_zero_iff.mp hs)
    dsimp only [c]
    nlinarith only [h]
  have hSchwarz := Complex.norm_le_norm_of_mapsTo_ball hg hMap
    (show g 0 = 0 by simp [g, hZero]) ht
  rw [show g t = (c : ℂ) * schwarzian (W t) z from rfl,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at hSchwarz
  dsimp only [c] at hSchwarz
  nlinarith only [hSchwarz]

set_option pp.fullNames true in
#print axioms weighted_schwarzian_le

end Bolza.PaperSkeleton.ThetaChart.QCSchwarzianDiskBound
