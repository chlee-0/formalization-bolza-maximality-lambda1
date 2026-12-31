/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassTrialCaps

/-! Holomorphic extensions for the three remaining rows without trial derivatives.
The field input in the SF row is the holomorphic extension of n2, including its density. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineValueAnalytic

open Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseDisk (diskC)
open KYNativeZEllipseDensity (densityC)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassComplexTrial (squareTrial)
open KYNativeZMassTrialCaps (Caps)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

def trialColumns (c : ℝ) (q t : ℂ) : ℂ × ℂ × ℂ :=
  let z := diskC c q t
  let w := diskC c q (-t)
  (squareTrial (translate z) (translate w),
    squareTrial (translate (turn z)) (translate (turnPartner w)), squareTrial z w)

def f2C (c : ℝ) (q t : ℂ) : ℂ :=
  let (a, b, d) := trialColumns c q t
  densityC c q t * (a + b + d) ^ 2

def sfC (n2 : ℂ) (c : ℝ) (q t : ℂ) : ℂ :=
  let (a, b, d) := trialColumns c q t
  3 * n2 * (a + b + d)

def u2C (c : ℝ) (q t : ℂ) : ℂ :=
  let (a, b, d) := trialColumns c q t
  densityC c q t * ((b - d) ^ 2 + (d - a) ^ 2 + (a - b) ^ 2) / 3

theorem analytic_of_frontier {r c X K Y : ℝ} {Q T N : ℂ → ℂ}
    (hr : 1 < r) (hX₀ : 0 ≤ X) (hXY : X + Y < 1)
    (hK : K * (1 + X) / 2 < 1) (hX : X < 1)
    (hf : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (T p)) (ellipse 0 1 r))
    (hg : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (-T p)) (ellipse 0 1 r))
    (hDensity : AnalyticOnNhd ℂ (fun p => densityC c (Q p) (T p)) (ellipse 0 1 r))
    (hN : AnalyticOnNhd ℂ N (ellipse 0 1 r))
    (hCaps : ∀ p ∈ frontier (ellipse 0 1 r),
      Caps X K Y (diskC c (Q p) (T p)) (diskC c (Q p) (-T p))) :
    AnalyticOnNhd ℂ (fun p => f2C c (Q p) (T p)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun p => sfC (N p) c (Q p) (T p)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun p => u2C c (Q p) (T p)) (ellipse 0 1 r) := by
  have h (p : ℂ) (hp : p ∈ ellipse 0 1 r) :=
    KYNativeZMassAnalytic.trial_columns_analyticAt hr hX₀ hXY hK hX hf hg hCaps hp
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hA, hB, hD⟩ := h p hp
    exact (hDensity p hp).mul (((hA.add hB).add hD).pow 2)
  · intro p hp
    obtain ⟨hA, hB, hD⟩ := h p hp
    exact (analyticAt_const.mul (hN p hp)).mul ((hA.add hB).add hD)
  · intro p hp
    obtain ⟨hA, hB, hD⟩ := h p hp
    have hDiff := (((hB.sub hD).pow 2).add ((hD.sub hA).pow 2)).add ((hA.sub hB).pow 2)
    exact ((hDensity p hp).mul hDiff).div_const

end Bolza.KYBall.KYNativeZNineValueAnalytic

#print axioms Bolza.KYBall.KYNativeZNineValueAnalytic.analytic_of_frontier
