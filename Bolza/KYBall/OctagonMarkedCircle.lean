/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinCircularMirror
import Bolza.KYBall.OctagonTrialBoundary
import Bolza.R2EOctagonBelyiSide.SectorReflection

/-! The two marked mirrors in the unscaled Klein coordinates of the trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonMarkedCircle

open scoped UpperHalfPlane
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinOctagonMirrors (coordinates coordinates_eq)
open OctagonTrialColumns (swapZX swapDenominator upsilon)
open OctagonTrialBoundary (axisReflection)

local notation "axis" => R2EOctagonBelyiSide.SectorReflection.mirror

/-- Reflection in the imaginary axis is the sign change of the second
Klein coordinate. -/
theorem klein_axis (z : ℍ) :
    coordinates (axis z) = axisReflection (coordinates z) := by
  have hn := R2EOctagonBelyiSide.SectorReflection.mirror_modulusSq z
  change Complex.normSq (axis z : ℂ) = Complex.normSq (z : ℂ) at hn
  rw [coordinates_eq, coordinates_eq, hn,
    R2EOctagonBelyiSide.SectorReflection.mirror_re]
  unfold axisReflection
  apply Prod.ext <;> dsimp only <;> ring

/-- The physical circle reflection is the same projective exchange used
by the X and Z columns. -/
theorem klein_circle (z : ℍ) :
    coordinates (KleinCircularMirror.mirror z) = swapZX (coordinates z) := by
  let c := Real.sqrt chi
  let k := 1 + chi
  let p := coordinates z
  have hχ : 0 < chi := by
    unfold chi
    exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hc : 0 < c := Real.sqrt_pos.mpr hχ
  have hk : 0 < k := by dsimp [k]; positivity
  have hχ₂ : chi ^ 2 + 2 * chi = 1 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    unfold chi
    nlinarith only [h]
  have hkχ : k * chi = 1 - chi := by
    dsimp [k]
    nlinarith only [hχ₂]
  have hku : k * upsilon = 2 * c := by
    have hu : upsilon = Real.sqrt 2 * c := by
      unfold upsilon
      rw [show 1 - chi ^ 2 = 2 * chi by linarith only [hχ₂],
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hu, ← mul_assoc]
    have he : k * Real.sqrt 2 = 2 := by
      dsimp [k, chi]
      nlinarith only [h]
    rw [he]
  let D := k - 2 * chi * (p.1 / c)
  have hd : D = k * swapDenominator p := by
    have hc₂ : c ^ 2 = chi := Real.sq_sqrt hχ.le
    unfold D swapDenominator
    have he : chi * (p.1 / c) = c * p.1 := by
      rw [← hc₂]
      field_simp [hc.ne'] <;> ring
    rw [mul_assoc 2 chi, he]
    calc
      k - 2 * (c * p.1) = k - (k * upsilon) * p.1 := by rw [hku]; ring
      _ = k * (1 - upsilon * p.1) := by ring
  have hscale := congrArg (fun q : Plane => (c * q.1, c * q.2))
    (KleinCircularMirror.normalized_mirror z)
  change (c * ((coordinates (KleinCircularMirror.mirror z)).1 / c),
      c * ((coordinates (KleinCircularMirror.mirror z)).2 / c)) =
    (c * ((2 - k * (p.1 / c)) / D), c * (((1 - chi) * (p.2 / c)) / D)) at hscale
  have horig (q : Plane) : (c * (q.1 / c), c * (q.2 / c)) = q := by
    apply Prod.ext <;> dsimp only <;> field_simp [hc.ne']
  rw [horig] at hscale
  rw [hscale, hd, swapZX]
  have h₁ : c * (2 - k * (p.1 / c)) = k * (upsilon - p.1) := by
    rw [mul_sub, mul_comm c 2, ← hku]
    field_simp [hc.ne'] <;> ring
  have h₂ : c * ((1 - chi) * (p.2 / c)) = k * (chi * p.2) := by
    rw [← hkχ]
    field_simp [hc.ne'] <;> ring
  apply Prod.ext <;> dsimp only <;> rw [← mul_div_assoc]
  · rw [h₁, mul_div_mul_left _ _ hk.ne']
  · rw [h₂, mul_div_mul_left _ _ hk.ne']

/-- The circle reflection reads the same column exchange in the reflected
marking used for the physical trial. -/
theorem klein_circle_reflected (z : ℍ) :
    coordinates (axis (KleinCircularMirror.mirror z)) = swapZX (coordinates (axis z)) := by
  rw [klein_axis, klein_axis, klein_circle]
  unfold swapZX swapDenominator axisReflection
  apply Prod.ext
  · rfl
  · simp only [mul_neg, neg_div]

end Bolza.KYBall.OctagonMarkedCircle

#print axioms Bolza.KYBall.OctagonMarkedCircle.klein_axis
#print axioms Bolza.KYBall.OctagonMarkedCircle.klein_circle
#print axioms Bolza.KYBall.OctagonMarkedCircle.klein_circle_reflected
