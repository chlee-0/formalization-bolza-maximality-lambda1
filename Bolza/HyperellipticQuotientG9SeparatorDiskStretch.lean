/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorDiskStretch

open Metric

abbrev Disk := ball (0 : ℂ) 1

private theorem gap_pos (z : Disk) : 0 < 1 - ‖z.val‖ ^ 2 := by
  have h := (sq_lt_sq₀ (norm_nonneg z.val) zero_le_one).mpr
    (mem_ball_zero_iff.mp z.property)
  simpa only [one_pow] using sub_pos.mpr h

private def stretch (z : Disk) : ℂ := (1 - ‖z.val‖ ^ 2)⁻¹ • z.val

private def compression (z : ℂ) : ℝ := 2 / (1 + Real.sqrt (1 + 4 * ‖z‖ ^ 2))

private theorem compression_pos (z : ℂ) : 0 < compression z :=
  div_pos (by norm_num) (by linarith [Real.sqrt_nonneg (1 + 4 * ‖z‖ ^ 2)])

private theorem compression_identity (z : ℂ) :
    1 - (compression z * ‖z‖) ^ 2 = compression z := by
  have hp : 0 ≤ 1 + 4 * ‖z‖ ^ 2 := by positivity
  have hs := Real.sq_sqrt hp
  have hd : 0 < 1 + Real.sqrt (1 + 4 * ‖z‖ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 + 4 * ‖z‖ ^ 2)]
  unfold compression
  field_simp [hd.ne']
  linear_combination hs

private def compress (z : ℂ) : Disk := by
  refine ⟨compression z • z, mem_ball_zero_iff.mpr ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (compression_pos z)]
  apply (sq_lt_sq₀ (mul_nonneg (compression_pos z).le (norm_nonneg z)) zero_le_one).mp
  rw [one_pow]
  linarith only [compression_identity z, compression_pos z]

private theorem stretch_compress (z : ℂ) : stretch (compress z) = z := by
  change (1 - ‖compression z • z‖ ^ 2)⁻¹ • (compression z • z) = z
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (compression_pos z), compression_identity,
    smul_smul, inv_mul_cancel₀ (compression_pos z).ne', one_smul]

private theorem norm_stretch (z : Disk) : ‖stretch z‖ = ‖z.val‖ / (1 - ‖z.val‖ ^ 2) := by
  rw [stretch, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (gap_pos z)),
    div_eq_mul_inv, mul_comm]

private theorem stretch_injective : Function.Injective stretch := by
  intro z w e
  have he := congrArg norm e
  rw [norm_stretch, norm_stretch] at he
  have hc := (div_eq_div_iff (gap_pos z).ne' (gap_pos w).ne').mp he
  have hf : (‖z.val‖ - ‖w.val‖) * (1 + ‖z.val‖ * ‖w.val‖) = 0 := by
    linear_combination hc
  have hn : ‖z.val‖ = ‖w.val‖ := sub_eq_zero.mp
    ((mul_eq_zero.mp hf).resolve_right (ne_of_gt (by positivity)))
  apply Subtype.ext
  change (1 - ‖z.val‖ ^ 2)⁻¹ • z.val = (1 - ‖w.val‖ ^ 2)⁻¹ • w.val at e
  rw [← hn] at e
  have h := congrArg (fun v : ℂ => (1 - ‖z.val‖ ^ 2) • v) e
  simpa only [smul_smul, mul_inv_cancel₀ (gap_pos z).ne', one_smul] using h

/-- The Cayley disk with its radial denominator absorbed into a global real chart. -/
@[no_expose] def diskStretch : Disk ≃ₜ ℂ where
  toFun := stretch
  invFun := compress
  left_inv z := stretch_injective (stretch_compress (stretch z))
  right_inv := stretch_compress
  continuous_toFun := by
    have h : Continuous (fun z : Disk => 1 - ‖z.val‖ ^ 2) :=
      continuous_const.sub (continuous_subtypeVal.norm.pow 2)
    exact (h.inv₀ (fun z => (gap_pos z).ne')).smul continuous_subtypeVal
  continuous_invFun := by
    have h : Continuous (fun z : ℂ => 1 + Real.sqrt (1 + 4 * ‖z‖ ^ 2)) :=
      continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))))
    have hc : Continuous compression :=
      continuous_const.div h (fun z => by
        have hp := Real.sqrt_nonneg (1 + 4 * ‖z‖ ^ 2)
        linarith)
    exact (hc.smul continuous_id).subtype_mk _

theorem diskStretch_apply (z : Disk) :
    diskStretch z = (1 - Complex.normSq z.val)⁻¹ • z.val := by
  unfold diskStretch
  change (1 - ‖z.val‖ ^ 2)⁻¹ • z.val = _
  rw [Complex.normSq_eq_norm_sq]

end Bolza.HyperellipticQuotientG9SeparatorDiskStretch
