/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartNativeClassification

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ClosedGeodesicsVertical

open scoped UpperHalfPlane MatrixGroups
open ThinPartFermi ThinPartUniformizingAction ThinPartNativeClassification ThinPartIsometryAnalytic

theorem vertical_coordinates (ell t : ℝ) :
    (lift ell (0, t)).re = 0 ∧ (lift ell (0, t)).im = Real.exp (ell * t) := by
  simp [lift_re, lift_im, x, y, scale]

theorem vertical_zero (ell : ℝ) : lift ell (0, 0) = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im
  · exact (vertical_coordinates ell 0).1
  · simpa only [mul_zero, Real.exp_zero, UpperHalfPlane.I_im] using
      (vertical_coordinates ell 0).2

private theorem vertical_probe_eq (a z w : ℍ) (ha : a.re = 0)
    (h : dist z a = dist w a) :
    (z.re ^ 2 + z.im ^ 2 + a.im ^ 2) * w.im =
      (w.re ^ 2 + w.im ^ 2 + a.im ^ 2) * z.im := by
  have hc := congrArg Real.cosh h
  rw [← probe_coe, ← probe_coe] at hc
  change ((z.re - a.re) ^ 2 + z.im ^ 2 + a.im ^ 2) / (2 * z.im * a.im) =
    ((w.re - a.re) ^ 2 + w.im ^ 2 + a.im ^ 2) / (2 * w.im * a.im) at hc
  rw [ha, sub_zero, sub_zero] at hc
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp hc
  apply mul_right_cancel₀ (show 2 * a.im ≠ 0 by positivity)
  linear_combination he

/-- Two distances to distinct vertical anchors determine the height. -/
theorem height_eq_of_two_distances (a b z w : ℍ) (ha : a.re = 0) (hb : b.re = 0)
    (hab : a.im ≠ b.im) (h₁ : dist z a = dist w a) (h₂ : dist z b = dist w b) :
    z.im = w.im := by
  have he : (a.im ^ 2 - b.im ^ 2) * (w.im - z.im) = 0 := by
    linear_combination vertical_probe_eq a z w ha h₁ - vertical_probe_eq b z w hb h₂
  have hne : a.im ^ 2 - b.im ^ 2 ≠ 0 := by
    intro hz
    apply hab
    exact (sq_eq_sq₀ a.im_pos.le b.im_pos.le).mp (sub_eq_zero.mp hz)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)).symm

theorem eq_of_two_vertical_distances (a b z w : ℍ) (ha : a.re = 0) (hb : b.re = 0)
    (hw : w.re = 0) (hab : a.im ≠ b.im)
    (h₁ : dist z a = dist w a) (h₂ : dist z b = dist w b) : z = w := by
  have hi := height_eq_of_two_distances a b z w ha hb hab h₁ h₂
  have he := vertical_probe_eq a z w ha h₁
  rw [hw, ← hi] at he
  have hr : z.re ^ 2 * z.im = 0 := by linear_combination he
  have hz : z.re = 0 := by
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hr).resolve_right z.im_ne_zero)
  exact UpperHalfPlane.ext_re_im (hz.trans hw.symm) hi

private theorem rotation_to_vertical_anchor (v z : ℍ) (hv : v.re = 0)
    (hd : dist z UpperHalfPlane.I = dist v UpperHalfPlane.I) :
    ∃ p : SL(2, ℝ), nativeSL2 p UpperHalfPlane.I = UpperHalfPlane.I ∧ nativeSL2 p v = z := by
  have hc := congrArg Real.cosh hd
  rw [← probe_coe, ← probe_coe] at hc
  change ((z.re - 0) ^ 2 + z.im ^ 2 + 1 ^ 2) / (2 * z.im * 1) =
    ((v.re - 0) ^ 2 + v.im ^ 2 + 1 ^ 2) / (2 * v.im * 1) at hc
  rw [hv] at hc
  have he := (div_eq_div_iff (by positivity) (by positivity)).mp hc
  have hz : v.im * (z.re ^ 2 + z.im ^ 2 + 1) = (v.im ^ 2 + 1) * z.im := by
    linear_combination he / 2
  let A := v.im * z.im - 1
  let B := -z.re
  by_cases hzero : A ^ 2 + B ^ 2 = 0
  · have ha : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hb : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    change v.im * z.im - 1 = 0 at ha
    change -z.re = 0 at hb
    have hx : z.re = 0 := by linarith
    refine ⟨rotation 0 1 (by norm_num), rotation_fixes_I _ _ _, ?_⟩
    apply rotation_sends <;> simp [hv, hx] <;> nlinarith
  · let r := Real.sqrt (A ^ 2 + B ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hzero))
    have hrr : r ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
    have hab : (A / r) ^ 2 + (B / r) ^ 2 = 1 := by
      field_simp [hr.ne']
      nlinarith
    refine ⟨rotation (A / r) (B / r) hab, rotation_fixes_I _ _ _, ?_⟩
    apply rotation_sends
    · rw [hv]
      dsimp [A, B]
      field_simp [hr.ne']
      ring
    · rw [hv]
      dsimp [A, B]
      field_simp [hr.ne']
      linear_combination -hz

/-- Any oriented pair at the vertical model distance is an isometric image of
the two vertical points. -/
theorem pair_normalization (ell s : ℝ) (hell : 0 < ell) (hs : 0 < s)
    (z w : ℍ) (hd : dist z w = ell * s) :
    ∃ e : ℍ ≃ᵢ ℍ, e (lift ell (0, 0)) = z ∧ e (lift ell (0, s)) = w := by
  obtain ⟨p, hp⟩ := nativeSL2_transitive z
  let e := nativeSL2 p
  let v := lift ell (0, s)
  have hdist : dist (e.symm w) UpperHalfPlane.I = dist v UpperHalfPlane.I := by
    calc
      _ = dist (e (e.symm w)) (e UpperHalfPlane.I) := (e.dist_eq _ _).symm
      _ = ell * s := by rw [e.apply_symm_apply, show e UpperHalfPlane.I = z from hp, dist_comm, hd]
      _ = _ := by rw [← vertical_zero ell, axis_distance, sub_zero, abs_of_pos (mul_pos hell hs)]
  obtain ⟨q, hq₀, hq₁⟩ :=
    rotation_to_vertical_anchor v (e.symm w) (vertical_coordinates ell s).1 hdist
  refine ⟨e * nativeSL2 q, ?_, ?_⟩
  · rw [vertical_zero]
    change e (nativeSL2 q UpperHalfPlane.I) = z
    rw [hq₀]
    exact hp
  · change e (nativeSL2 q v) = w
    rw [hq₁, e.apply_symm_apply]

end Bolza.PaperSkeleton.ClosedGeodesicsVertical
