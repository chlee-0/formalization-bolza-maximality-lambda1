/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalLatitude

open Set Metric Topology

def halfWidth (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

def latitudePoint (y : ℝ) (u : unitInterval) : ℂ :=
  (((2 * u.val - 1) * halfWidth y : ℝ) : ℂ) + (y : ℂ) * Complex.I

theorem latitudePoint_continuous : Continuous (fun p : ℝ × unitInterval => latitudePoint p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × unitInterval => halfWidth p.1) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
  have hu : Continuous (fun p : ℝ × unitInterval => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact (Complex.continuous_ofReal.comp (((continuous_const.mul hu).sub continuous_const).mul hc)).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)

theorem latitudePoint_re (y : ℝ) (u : unitInterval) : (latitudePoint y u).re = (2 * u.val - 1) * halfWidth y := by
  simp [latitudePoint, Complex.add_re, Complex.mul_re]

theorem latitudePoint_im (y : ℝ) (u : unitInterval) : (latitudePoint y u).im = y := by
  simp [latitudePoint, Complex.add_im, Complex.mul_im]

private theorem halfWidth_pos {y : ℝ} (hy : y ^ 2 < 1) : 0 < halfWidth y :=
  Real.sqrt_pos.mpr (sub_pos.mpr hy)

private theorem halfWidth_sq {y : ℝ} (hy : y ^ 2 < 1) : halfWidth y ^ 2 = 1 - y ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr hy.le)

private theorem latitudePoint_norm_sq (y : ℝ) (u : unitInterval) :
    ‖latitudePoint y u‖ ^ 2 = ((2 * u.val - 1) * halfWidth y) ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, latitudePoint_re, latitudePoint_im] <;> ring

theorem latitudePoint_mem_closedBall {y : ℝ} (hy : y ^ 2 < 1) (u : unitInterval) :
    latitudePoint y u ∈ closedBall (0 : ℂ) 1 := by
  have hw := halfWidth_pos hy
  have hcoeff : |2 * u.val - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith only [u.property.1], by linarith only [u.property.2]⟩
  have habs : |(2 * u.val - 1) * halfWidth y| ≤ halfWidth y := by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_right hcoeff hw.le).trans_eq (one_mul _)
  have hsq : ((2 * u.val - 1) * halfWidth y) ^ 2 ≤ halfWidth y ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hw.le).mpr habs
  apply mem_closedBall_zero_iff.mpr
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [latitudePoint_norm_sq]
  nlinarith only [hsq, halfWidth_sq hy]

theorem latitudePoint_injective {y : ℝ} (hy : y ^ 2 < 1) : Function.Injective (latitudePoint y) := by
  intro u v h
  have he : (2 * u.val - 1) * halfWidth y = (2 * v.val - 1) * halfWidth y := by
    simpa only [latitudePoint_re] using congrArg Complex.re h
  have hc := mul_right_cancel₀ (halfWidth_pos hy).ne' he
  exact Subtype.ext (by linarith only [hc])

/-- Every point on a nondegenerate horizontal slice has a parameter on the
unit interval. The parameter increases from the left end to the right end. -/
theorem exists_latitudePoint {z : ℂ} {y : ℝ} (hy : y ^ 2 < 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) (him : z.im = y) :
    ∃ u : unitInterval, latitudePoint y u = z := by
  have hw := halfWidth_pos hy
  have hnorm := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr (mem_closedBall_zero_iff.mp hz)
  rw [Complex.sq_norm, Complex.normSq_apply, him] at hnorm
  have hsq : z.re ^ 2 ≤ halfWidth y ^ 2 := by nlinarith only [hnorm, halfWidth_sq hy]
  have habs : |z.re| ≤ halfWidth y := (sq_le_sq₀ (abs_nonneg _) hw.le).mp (by simpa only [sq_abs] using hsq)
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  have hl' : -1 ≤ z.re / halfWidth y := (le_div_iff₀ hw).mpr (by simpa only [neg_mul, one_mul] using hl)
  have hr' : z.re / halfWidth y ≤ 1 := (div_le_iff₀ hw).mpr (by simpa only [one_mul] using hr)
  let u : unitInterval := ⟨(z.re / halfWidth y + 1) / 2, by linarith only [hl'], by linarith only [hr']⟩
  refine ⟨u, Complex.ext ?_ ?_⟩
  · rw [latitudePoint_re]
    have he : 2 * u.val - 1 = z.re / halfWidth y := by dsimp [u]; ring
    rw [he, div_mul_cancel₀ _ hw.ne']
  · rw [latitudePoint_im, him]

theorem latitudePoint_mem_sphere_iff {y : ℝ} (hy : y ^ 2 < 1) (u : unitInterval) :
    latitudePoint y u ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1 := by
  have hw := halfWidth_pos hy
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    latitudePoint_norm_sq, one_pow]
  constructor
  · intro hs
    have he' : ((2 * u.val - 1) * halfWidth y) ^ 2 = halfWidth y ^ 2 := by
      linarith only [hs, halfWidth_sq hy]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he' with h | h
    · right
      apply Subtype.ext
      change u.val = 1
      have hc := mul_right_cancel₀ hw.ne' (h.trans (one_mul _).symm)
      linarith only [hc]
    · left
      apply Subtype.ext
      change u.val = 0
      have hn : -halfWidth y = (-1) * halfWidth y := by rw [neg_mul, one_mul]
      have hc := mul_right_cancel₀ hw.ne' (h.trans hn)
      linarith only [hc]
  · intro hu
    rcases hu with rfl | rfl
    · change ((2 * (0 : ℝ) - 1) * halfWidth y) ^ 2 + y ^ 2 = 1
      nlinarith only [halfWidth_sq hy]
    · change ((2 * (1 : ℝ) - 1) * halfWidth y) ^ 2 + y ^ 2 = 1
      nlinarith only [halfWidth_sq hy]

end Bolza.CutMeshPlanarNormalLatitude
