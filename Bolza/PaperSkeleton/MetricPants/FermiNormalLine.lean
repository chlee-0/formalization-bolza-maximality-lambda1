/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LorentzLineMotion
public import Bolza.ThinPartFermi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.FermiNormalLine

open Set Real HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open ThinPartFermi MetricPants.LorentzLineMotion
open scoped UpperHalfPlane

private def vertical : GeodesicLine :=
  ⟨(1, 0, 0), by norm_num [form]⟩

private theorem fermiScale_pos (ell t : ℝ) : 0 < scale ell t := by
  unfold scale
  exact exp_pos _

private def round (a : ℝ) (ha : 0 < a) : GeodesicLine :=
  ⟨(0, (a ^ 2 + 1) / (2 * a), (a ^ 2 - 1) / (2 * a)), by
    dsimp [form]
    field_simp [ha.ne']
    <;> ring⟩

private theorem vertical_carrier : vertical.carrier = {w : ℍ | w.re = 0} := by
  ext w
  change form (coord w) vertical.outward = 0 ↔ w.re = 0
  simp [form, coord, vertical, div_eq_zero_iff, w.im_ne_zero]

private theorem round_mem_iff (a : ℝ) (ha : 0 < a) (w : ℍ) :
    w ∈ (round a ha).carrier ↔ w.re ^ 2 + w.im ^ 2 = a ^ 2 := by
  change form (coord w) (round a ha).outward = 0 ↔ _
  have hs : form (coord w) (round a ha).outward =
      (w.re ^ 2 + w.im ^ 2 - a ^ 2) / (2 * w.im * a) := by
    dsimp [form, coord, round]
    field_simp [ha.ne', w.im_ne_zero]
    <;> ring
  rw [hs, div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero two_ne_zero w.im_ne_zero) ha.ne'),
    sub_eq_zero]

private theorem norm_sq_lift (ell r t : ℝ) :
    (lift ell (r, t)).re ^ 2 + (lift ell (r, t)).im ^ 2 = scale ell t ^ 2 := by
  rw [lift_re, lift_im]
  dsimp [x, y]
  rw [tanh_eq_sinh_div_cosh]
  have he : sinh r ^ 2 + 1 = cosh r ^ 2 := by linarith only [cosh_sq_sub_sinh_sq r]
  calc
    (scale ell t * (sinh r / cosh r)) ^ 2 + (scale ell t / cosh r) ^ 2 =
        scale ell t ^ 2 * ((sinh r ^ 2 + 1) / cosh r ^ 2) := by
      field_simp [(cosh_pos r).ne'] <;> ring
    _ = _ := by rw [he, div_self (pow_ne_zero _ (cosh_pos r).ne'), mul_one]

private theorem lift_mem_round_iff {ell : ℝ} (hell : 0 < ell) (r s t : ℝ) :
    lift ell (r, s) ∈ (round (scale ell t) (fermiScale_pos ell t)).carrier ↔ s = t := by
  rw [round_mem_iff, norm_sq_lift]
  constructor
  · intro h
    have he : scale ell s = scale ell t :=
      (sq_eq_sq₀ (fermiScale_pos ell s).le (fermiScale_pos ell t).le).mp h
    unfold scale at he
    exact mul_left_cancel₀ hell.ne' (exp_injective he)
  · rintro rfl
    rfl

private theorem lift_zero_mem_vertical (ell t : ℝ) : lift ell (0, t) ∈ vertical.carrier := by
  rw [vertical_carrier]
  change (lift ell (0, t)).re = 0
  simp [lift_re, x]

/-- A perpendicular through the foot of a native Fermi chart is exactly
the radial line at the angular coordinate of that foot. -/
theorem fermi_mem_perpendicular_iff (e : ℍ ≃ᵢ ℍ) {ell : ℝ} (hell : 0 < ell)
    (L P : GeodesicLine) (hL : L.carrier = e '' {w : ℍ | w.re = 0})
    (hP : P.Perpendicular L) (t : ℝ) (hfoot : e (lift ell (0, t)) ∈ P.carrier)
    (r s : ℝ) : e (lift ell (r, s)) ∈ P.carrier ↔ s = t := by
  let V := transportLine e vertical
  let Q := transportLine e (round (scale ell t) (fermiScale_pos ell t))
  let p := e (lift ell (0, t))
  have hV : V.carrier = L.carrier := by
    rw [show V.carrier = e '' vertical.carrier from transportLine_carrier _ _, vertical_carrier, hL]
  have hQV : Q.Perpendicular V :=
    (transportLine_perpendicular _ _ _).mpr (by norm_num [round, vertical, GeodesicLine.Perpendicular, form])
  have hQL : Q.Perpendicular L := perpendicular_of_same_carrier L V Q hV.symm hQV
  have hpL : p ∈ L.carrier := by
    rw [← hV, show V.carrier = e '' vertical.carrier from transportLine_carrier _ _]
    exact mem_image_of_mem _ (lift_zero_mem_vertical ell t)
  have hpQ : p ∈ Q.carrier := by
    rw [show Q.carrier = e '' (round (scale ell t) (fermiScale_pos ell t)).carrier from
      transportLine_carrier _ _]
    exact mem_image_of_mem _ ((lift_mem_round_iff hell 0 t t).mpr rfl)
  have he := perpendiculars_eq_of_intersection L P Q hP hQL hpL hfoot hfoot hpQ
  rw [he, show Q.carrier = e '' (round (scale ell t) (fermiScale_pos ell t)).carrier from
      transportLine_carrier _ _,
    e.injective.mem_set_image]
  exact lift_mem_round_iff hell r s t

end Bolza.PaperSkeleton.MetricPants.FermiNormalLine
