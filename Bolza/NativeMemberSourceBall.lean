/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.NativeMemberBound
public import Bolza.FormNearKernelLoads

/-! Coefficient control on a harmonic-chart WP norm ball.

The evaluation constant is at most S = √0.298793 by
`WPNativeBolzaEvaluation.evaluationConstant_sq_upper`. For 0 ≤ s ≤ 2483/10000,
the exact margin in `source_ball_margin` gives S · s ≤ 136/1000.
Under `S_B`, the coefficient norm along a unit direction therefore stays below one
and (1 − S · s)/(1 + S · s) is at least 54/71.

This verifies the coefficient estimate. Chart coverage and local maximality on the
ball require separate arguments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeMemberSourceBall
open Complex Set Topology MeasureTheory
open GluedCurve

local notation "csys" => LocalMaximalityWPNorm.evaluationConstant WPNativeBolzaEvaluation.systole

/-- The archived source constant `S = √0.298793`. -/
def sourceS : ℝ := Real.sqrt 0.298793

theorem sourceS_pos : 0 < sourceS := Real.sqrt_pos.mpr (by norm_num)

/-- `c_sys ≤ √0.298793`. -/
theorem csys_le_sourceS : csys ≤ sourceS :=
  (le_abs_self _).trans (Real.abs_le_sqrt WPNativeBolzaEvaluation.evaluationConstant_sq_upper)

/-- The coefficient gate at the end of the range: `√0.298793 · (2483/10000) < 136/1000`. -/
theorem source_ball : sourceS * (2483 / 10000) < 136 / 1000 := by
  have h : sourceS * (2483 / 10000) = Real.sqrt (0.298793 * (2483 / 10000) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 0.298793),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2483 / 10000), sourceS]
  rw [h, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 136 / 1000)]
  norm_num

/-- The exact margin of `source_ball` in squares. -/
theorem source_ball_margin :
    ((136 : ℝ) / 1000) ^ 2 - 0.298793 * (2483 / 10000) ^ 2 = 7454803823 / 10 ^ 14 := by
  norm_num

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- Pointwise coefficient control at `S = √0.298793` and WP size `0 ≤ s ≤ 2483/10000`, with the
source-ball gate `S s ≤ 0.136` and `α = (1 − S s)/(1 + S s) ≥ 54/71`. -/
theorem member_source_bound (hS : WPNativeBolzaEvaluation.S_B) (xh yh : Fin 3 → ℝ)
    (h : ∑ m, xh m ^ 2 + ∑ m, yh m ^ 2 = 1) (s : ℝ) (hs : 0 ≤ s) (hr : s ≤ 2483 / 10000) :
    ((∀ p, ‖T3NativeFullEnergy.nativeMu G (s • T3Corrector.DT xh) (s • T3Corrector.DT yh) p‖ ≤
        sourceS * s) ∧ sourceS * s < 1) ∧
      sourceS * s ≤ 136 / 1000 ∧
      (54 : ℝ) / 71 ≤ (1 - sourceS * s) / (1 + sourceS * s) := by
  have hle : sourceS * s ≤ sourceS * (2483 / 10000) :=
    mul_le_mul_of_nonneg_left hr sourceS_pos.le
  have hgate : sourceS * s ≤ 136 / 1000 := (hle.trans source_ball.le)
  have h1 : sourceS * s < 1 := by linarith
  have hk : 0 ≤ sourceS * s := mul_nonneg sourceS_pos.le hs
  exact ⟨NativeMemberBound.member_bound G hS xh yh h sourceS s csys_le_sourceS hs h1, hgate,
    FormNearKernelLoads.alpha_ge (sourceS * s) hk hgate⟩

end Bolza.NativeMemberSourceBall

run_cmd do
  for n in [``Bolza.NativeMemberSourceBall.sourceS, ``Bolza.NativeMemberSourceBall.sourceS_pos,
      ``Bolza.NativeMemberSourceBall.csys_le_sourceS, ``Bolza.NativeMemberSourceBall.source_ball,
      ``Bolza.NativeMemberSourceBall.source_ball_margin,
      ``Bolza.NativeMemberSourceBall.member_source_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.NativeMemberSourceBall.sourceS
#print axioms Bolza.NativeMemberSourceBall.sourceS_pos
#print axioms Bolza.NativeMemberSourceBall.csys_le_sourceS
#print axioms Bolza.NativeMemberSourceBall.source_ball
#print axioms Bolza.NativeMemberSourceBall.source_ball_margin
#print axioms Bolza.NativeMemberSourceBall.member_source_bound
