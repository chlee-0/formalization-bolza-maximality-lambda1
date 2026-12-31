/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHyperbolicDistance
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.Coordinates
open scoped UpperHalfPlane
open Real

/-- Linear coordinates used for Buser's matrix calculations. All geometric distances
and sets in the construction are on Mathlib's upper half-plane. -/
abbrev Vec := ℝ × ℝ × ℝ

def form (u v : Vec) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 - u.2.2 * v.2.2

theorem form_comm (u v : Vec) : form u v = form v u := by
  unfold form
  ring

@[simp] theorem form_add_left (u v w : Vec) : form (u + v) w = form u w + form v w := by
  change (u.1 + v.1) * w.1 + (u.2.1 + v.2.1) * w.2.1 -
    (u.2.2 + v.2.2) * w.2.2 = _
  unfold form
  ring

@[simp] theorem form_smul_left (a : ℝ) (u v : Vec) : form (a • u) v = a * form u v := by
  change (a * u.1) * v.1 + (a * u.2.1) * v.2.1 - (a * u.2.2) * v.2.2 = _
  unfold form
  ring

@[simp] theorem form_neg_left (u v : Vec) : form (-u) v = -form u v := by
  change (-u.1) * v.1 + (-u.2.1) * v.2.1 - (-u.2.2) * v.2.2 = _
  unfold form
  ring

@[simp] theorem form_sub_left (u v w : Vec) : form (u - v) w = form u w - form v w := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, sub_eq_add_neg]

@[simp] theorem form_add_right (u v w : Vec) : form u (v + w) = form u v + form u w := by
  rw [form_comm u (v + w), form_add_left, form_comm v u, form_comm w u]

@[simp] theorem form_smul_right (a : ℝ) (u v : Vec) : form u (a • v) = a * form u v := by
  rw [form_comm u, form_smul_left, form_comm v u]

@[simp] theorem form_neg_right (u v : Vec) : form u (-v) = -form u v := by
  rw [form_comm u, form_neg_left, form_comm v u]

@[simp] theorem form_sub_right (u v w : Vec) : form u (v - w) = form u v - form u w := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, sub_eq_add_neg]

def coord (z : ℍ) : Vec :=
  (z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im),
    (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im))

/-- The pullback of the form is the cosh of Mathlib's native distance, with Buser's sign. -/
theorem form_coord (z w : ℍ) : form (coord z) (coord w) = -cosh (dist z w) := by
  rw [UpperHalfPlane.cosh_dist']
  dsimp [form, coord]
  field_simp [z.im_ne_zero, w.im_ne_zero]
  <;> ring

@[simp] theorem form_coord_self (z : ℍ) : form (coord z) (coord z) = -1 := by
  simp [form_coord]

theorem coord_time_pos (z : ℍ) : 0 < (coord z).2.2 := by
  exact div_pos (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) (mul_pos (by norm_num) z.im_pos)

theorem time_sub_pos {v : Vec} (hv : form v v = -1) (ht : 0 < v.2.2) :
    0 < v.2.2 - v.2.1 := by
  have hv' : v.1 ^ 2 + v.2.1 ^ 2 - v.2.2 ^ 2 = -1 := by
    simpa [form, pow_two] using hv
  by_contra! h
  have hs := mul_nonneg (show 0 ≤ v.2.1 - v.2.2 by linarith)
    (show 0 ≤ v.2.1 + v.2.2 by linarith)
  nlinarith [sq_nonneg v.1]

def point (v : Vec) (hv : form v v = -1) (ht : 0 < v.2.2) : ℍ :=
  ⟨⟨v.1 / (v.2.2 - v.2.1), 1 / (v.2.2 - v.2.1)⟩, one_div_pos.mpr (time_sub_pos hv ht)⟩

theorem coord_point (v : Vec) (hv : form v v = -1) (ht : 0 < v.2.2) :
    coord (point v hv ht) = v := by
  have hd := ne_of_gt (time_sub_pos hv ht)
  have hv' : v.1 ^ 2 + 1 = (v.2.2 - v.2.1) * (v.2.2 + v.2.1) := by
    dsimp [form] at hv
    nlinarith
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (v.1 / (v.2.2 - v.2.1)) / (1 / (v.2.2 - v.2.1)) = v.1
    field_simp [hd]
  · change ((v.1 / (v.2.2 - v.2.1)) ^ 2 + (1 / (v.2.2 - v.2.1)) ^ 2 - 1) /
        (2 * (1 / (v.2.2 - v.2.1))) = v.2.1
    have he : (v.1 / (v.2.2 - v.2.1)) ^ 2 + (1 / (v.2.2 - v.2.1)) ^ 2 =
        (v.2.2 + v.2.1) / (v.2.2 - v.2.1) := by
      field_simp [hd]
      linear_combination hv'
    rw [he]
    field_simp [hd]
    <;> ring
  · change ((v.1 / (v.2.2 - v.2.1)) ^ 2 + (1 / (v.2.2 - v.2.1)) ^ 2 + 1) /
        (2 * (1 / (v.2.2 - v.2.1))) = v.2.2
    have he : (v.1 / (v.2.2 - v.2.1)) ^ 2 + (1 / (v.2.2 - v.2.1)) ^ 2 =
        (v.2.2 + v.2.1) / (v.2.2 - v.2.1) := by
      field_simp [hd]
      linear_combination hv'
    rw [he]
    field_simp [hd]
    <;> ring

theorem coord_injective : Function.Injective coord := by
  intro z w h
  apply dist_eq_zero.mp
  have hc : cosh (dist z w) = cosh 0 := by
    have he := form_coord z w
    rw [h, form_coord_self] at he
    rw [cosh_zero]
    linarith
  exact cosh_strictMonoOn.injOn dist_nonneg (le_refl _) hc

/-- Lorentz cross product with the last coordinate carrying the opposite sign. -/
def normal (u v : Vec) : Vec :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2,
    u.2.1 * v.1 - u.1 * v.2.1)

@[simp] theorem form_normal_left (u v : Vec) : form (normal u v) u = 0 := by
  unfold form normal
  dsimp only
  ring

@[simp] theorem form_normal_right (u v : Vec) : form (normal u v) v = 0 := by
  unfold form normal
  dsimp only
  ring

theorem form_normal_normal (u v s t : Vec) :
    form (normal u v) (normal s t) = form u t * form v s - form u s * form v t := by
  unfold form normal
  dsimp only
  ring

/-- Coordinates in an orthogonal frame with one time direction and two spatial directions. -/
theorem frame_expansion (p n m v : Vec)
    (hp : form p p = -1) (hn : form n n = 1) (hm : form m m = 1)
    (hpn : form p n = 0) (hpm : form p m = 0) (hnm : form n m = 0) :
    v = (-form p v) • p + form n v • n + form m v • m := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![p.1, n.1, m.1; p.2.1, n.2.1, m.2.1; p.2.2, n.2.2, m.2.2]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-p.1, -p.2.1, p.2.2; n.1, n.2.1, -n.2.2; m.1, m.2.1, -m.2.2]
  have hnp := (form_comm n p).trans hpn
  have hmp := (form_comm m p).trans hpm
  have hmn := (form_comm m n).trans hnm
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      dsimp [form] at hp hn hm hpn hpm hnm hnp hmp hmn <;>
      nlinarith only [hp, hn, hm, hpn, hpm, hnm, hnp, hmp, hmn]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have h (i : Fin 3) := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ =>
    M.mulVec ![v.1, v.2.1, v.2.2]) hAB) i
  simp only [Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have he := h 0
    simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at he
    change v.1 = (-form p v) * p.1 + form n v * n.1 + form m v * m.1
    unfold form
    linear_combination -he
  · have he := h 1
    simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at he
    change v.2.1 = (-form p v) * p.2.1 + form n v * n.2.1 + form m v * m.2.1
    unfold form
    linear_combination -he
  · have he := h 2
    simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at he
    change v.2.2 = (-form p v) * p.2.2 + form n v * n.2.2 + form m v * m.2.2
    unfold form
    linear_combination -he

end Bolza.HyperbolicPolygons.Coordinates
