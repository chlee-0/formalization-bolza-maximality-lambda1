/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesCrosscutRim
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesRealDiameter

open Set Metric TauCeti G4TorusSidesCrosscutRim

/-- The real diameter with its left-to-right parameter. -/
def realDiameter : Path (-1 : ℂ) 1 where
  toFun t := ((2 * t.val - 1 : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_subtypeVal).sub continuous_const)
  source' := by
    change (((2 * 0 - 1 : ℝ)) : ℂ) = -1
    norm_num
  target' := by
    change (((2 * 1 - 1 : ℝ)) : ℂ) = 1
    norm_num

theorem realDiameter_apply (t : unitInterval) :
    realDiameter t = ((2 * t.val - 1 : ℝ) : ℂ) := rfl

theorem realDiameter_crosscut : realDiameter.IsCrosscut (ball (0 : ℂ) 1) := by
  apply Path.isCrosscut_def.mpr
  rw [frontier_ball (0 : ℂ) one_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t h
    rw [realDiameter_apply, realDiameter_apply] at h
    apply Subtype.ext
    have hre := Complex.ofReal_injective h
    linarith only [hre]
  · exact mem_sphere_zero_iff_norm.mpr (by norm_num [norm_neg])
  · exact mem_sphere_zero_iff_norm.mpr (by norm_num)
  · intro t ht
    have ht₀ : (0 : ℝ) < t.val := ht.1
    have ht₁ : t.val < (1 : ℝ) := ht.2
    rw [mem_ball_zero_iff, realDiameter_apply, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩

theorem im_eq_zero_iff_mem_realDiameter (z : Disk) :
    z.val.im = 0 ↔ z.val ∈ range realDiameter := by
  constructor
  · intro hz
    have h : |z.val.re| ≤ 1 :=
      (Complex.abs_re_le_norm z.val).trans (mem_closedBall_zero_iff.mp z.property)
    have h' := abs_le.mp h
    let t : unitInterval := ⟨(z.val.re + 1) / 2, ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩
    refine ⟨t, ?_⟩
    rw [realDiameter_apply]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      change 2 * ((z.val.re + 1) / 2) - 1 = z.val.re
      linarith
    · rw [Complex.ofReal_im, hz]
  · rintro ⟨t, ht⟩
    rw [← ht, realDiameter_apply, Complex.ofReal_im]

end Bolza.G4TorusSidesRealDiameter
