/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Gendulphe.Prop31.Certificate
import Bolza.Gendulphe.Prop31.Inequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Bolza.Gendulphe.Prop31.Hyperbolic

open Real Certificate Inequality

theorem exp_poly_cast (x : ℚ) : ((expPoly x : ℚ) : ℝ) = expPoly (x : ℝ) := by
  simp only [expPoly, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]

private theorem sum_exp_poly (x : ℝ) :
    (∑ i ∈ Finset.range 9, x ^ i / (i.factorial : ℝ)) = expPoly x := by
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, expPoly] <;> ring

theorem exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    0 < (expLo x : ℝ) ∧ (expLo x : ℝ) ≤ exp x ∧ exp x ≤ (expHi x : ℝ) := by
  have hz : 0 ≤ (x : ℝ) / 2 := by
    have hx' : 0 ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx
    positivity
  have hz1 : (x : ℝ) / 2 ≤ 1 := by
    have hx' : (x : ℝ) ≤ 2 := by
      simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hx2
    linarith
  have hp : 0 < expPoly ((x : ℝ) / 2) := by
    unfold expPoly
    positivity
  have hlow := Real.sum_le_exp_of_nonneg hz 9
  rw [sum_exp_poly] at hlow
  have hhigh := Real.exp_bound' hz hz1 (n := 9) (by norm_num)
  rw [sum_exp_poly] at hhigh
  have hz9 : ((x : ℝ) / 2) ^ 9 ≤ 1 := pow_le_one₀ hz hz1
  have herr : ((x : ℝ) / 2) ^ 9 * (9 + 1) / ((Nat.factorial 9 : ℝ) * 9) ≤
      (1 / 100000 : ℝ) := by
    norm_num [Nat.factorial_succ] <;> linarith only [hz9]
  have hupper := hhigh.trans (add_le_add_right herr _)
  simp only [expLo, expHi, Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, exp_poly_cast]
  have hexp : exp (x : ℝ) = exp ((x : ℝ) / 2) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [hexp]
  have hp' : 0 ≤ expPoly ((x : ℝ) / 2) + 1 / 100000 := hp.le.trans (le_add_of_nonneg_right (by norm_num))
  exact ⟨pow_pos hp 2, (sq_le_sq₀ hp.le (exp_pos _).le).2 hlow,
    (sq_le_sq₀ (exp_pos _).le hp').2 hupper⟩

theorem sinh_enclosure (x : ℚ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    (sinhLo x : ℝ) ≤ sinh x ∧ sinh x ≤ (sinhHi x : ℝ) := by
  obtain ⟨hp, hl, hu⟩ := exp_enclosure x hx hx2
  have hlowInv := one_div_le_one_div_of_le hp hl
  have hhighInv := one_div_le_one_div_of_le (exp_pos (x : ℝ)) hu
  rw [Real.sinh_eq, Real.exp_neg, ← one_div]
  simp only [sinhLo, sinhHi, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  constructor <;> linarith only [hl, hu, hlowInv, hhighInv]

theorem cosh_enclosure (x : ℚ) (hx : 0 ≤ x) (hx2 : x ≤ 2) :
    (coshLo x : ℝ) ≤ cosh x ∧ cosh x ≤ (coshHi x : ℝ) := by
  obtain ⟨hp, hl, hu⟩ := exp_enclosure x hx hx2
  have hlowInv := one_div_le_one_div_of_le hp hl
  have hhighInv := one_div_le_one_div_of_le (exp_pos (x : ℝ)) hu
  rw [Real.cosh_eq, Real.exp_neg, ← one_div]
  simp only [coshLo, coshHi, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  constructor <;> linarith only [hl, hu, hlowInv, hhighInv]

theorem cosh_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cosh x ≤ cosh y := by
  exact cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)] using h)

theorem le_of_cosh_le {x y : ℝ} (hy : 0 ≤ y) (h : cosh x ≤ cosh y) : x ≤ y := by
  simpa only [abs_of_nonneg hy] using (le_abs_self x).trans (cosh_le_cosh.mp h)

theorem sinh_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sinh x := sinh_nonneg_iff.mpr hx

theorem tanh_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nn hx) (cosh_pos _).le

theorem tanh_sq_mul (x : ℝ) : tanh x ^ 2 * cosh x ^ 2 = cosh x ^ 2 - 1 := by
  rw [tanh_eq_sinh_div_cosh, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (cosh_pos x).ne'),
    sinh_sq]

theorem tanh_sq_lower {x u : ℝ} (hu : 0 < u) (hc : u ≤ cosh x ^ 2) :
    (u - 1) / u ≤ tanh x ^ 2 := by
  have hx := pow_pos (cosh_pos x) 2
  have heq : tanh x ^ 2 = 1 - 1 / cosh x ^ 2 := by
    calc
      tanh x ^ 2 = (cosh x ^ 2 - 1) / cosh x ^ 2 :=
        (eq_div_iff hx.ne').2 (tanh_sq_mul x)
      _ = _ := by field_simp [hx.ne'] <;> ring
  have h : (u - 1) / u = 1 - 1 / u := by field_simp [hu.ne'] <;> ring
  rw [heq, h]
  linarith [one_div_le_one_div_of_le hu hc]

theorem tanh_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : tanh x ≤ tanh y := by
  have hcx := cosh_pos x
  have hcy := cosh_pos y
  have h := tanh_sq_lower (pow_pos hcx 2)
    ((sq_le_sq₀ hcx.le hcy.le).mpr (cosh_mono hx hxy))
  rw [← tanh_sq_mul x, mul_div_cancel_right₀ _ (pow_ne_zero _ hcx.ne')] at h
  exact (sq_le_sq₀ (tanh_nn hx) (tanh_nn (hx.trans hxy))).1 h

theorem tanh_enclosure (x : ℚ) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hs : 0 ≤ sinhLo x) :
    (tanhLo x : ℝ) ≤ tanh x := by
  have hlo : 0 ≤ (sinhLo x : ℝ) := Rat.cast_nonneg.mpr hs
  have hch := (cosh_enclosure x hx hx2).2
  have hpos := cosh_pos (x : ℝ)
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [tanhLo, Rat.cast_div]
  exact (div_le_div_of_nonneg_left hlo hpos hch).trans
    (div_le_div_of_nonneg_right (sinh_enclosure x hx hx2).1 hpos.le)

theorem tanh_a_floor {a : ℝ} (ha : 0 ≤ a) (h : (13 / 5 : ℝ) ≤ cosh a) :
    (tanhFloor : ℝ) ≤ tanh a := by
  have hsq : (169 / 25 : ℝ) ≤ cosh a ^ 2 := by
    have hh := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 13 / 5) (cosh_pos _).le).2 h
    norm_num at hh ⊢
    exact hh
  have h := tanh_sq_lower (by norm_num : (0 : ℝ) < 169 / 25) hsq
  apply (sq_le_sq₀ (by norm_num [tanhFloor]) (tanh_nn ha)).1
  exact le_trans (by norm_num [tanhFloor]) h

theorem upper_cosh_of_sinh {x s u : ℝ} (hx : 0 ≤ sinh x) (hs : sinh x ≤ s)
    (hu : 0 ≤ u) (h : 1 + s ^ 2 ≤ u ^ 2) : cosh x ≤ u := by
  apply (sq_le_sq₀ (cosh_pos x).le hu).1
  rw [cosh_sq']
  exact (add_le_add_right ((sq_le_sq₀ hx (hx.trans hs)).2 hs) 1).trans h

theorem lower_cosh_sq_of_sinh {x s : ℝ} (hs : 0 ≤ s) (hx : s ≤ sinh x) :
    1 + s ^ 2 ≤ cosh x ^ 2 := by
  rw [cosh_sq']
  exact add_le_add_right ((sq_le_sq₀ hs (hs.trans hx)).2 hx) 1

theorem cosh_half_sq (x : ℝ) : cosh (x / 2) ^ 2 = (cosh x + 1) / 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, sinh_sq] at h
  linarith only [h]

theorem e_cap {r : ℝ} (g : Inputs r) : cosh g.e ≤ 36 / 25 := by
  have hf := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 72 / 25) (cosh_pos g.f).le).2 g.f_floor
  have hr := (sq_le_sq₀ (cosh_pos r).le (by norm_num : (0 : ℝ) ≤ 72 / 25)).2 g.r_cap
  by_contra! he
  have he' : 2 * (36 / 25 - 1 : ℝ) < 2 * (cosh g.e - 1) := by linarith
  have hp := mul_lt_mul_of_pos_left he' (sq_pos_of_pos (cosh_pos g.f))
  have hconst := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ 2 * (36 / 25 - 1 : ℝ) by norm_num)
  have htrig := sinh_sq r
  nlinarith only [hp, hconst, hr, htrig, g.f_radius_sq]

theorem a_floor {r : ℝ} (g : Inputs r) : 13 / 5 ≤ cosh g.a := by
  have hf := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 72 / 25) (cosh_pos g.f).le).2 g.f_floor
  rw [g.f_pentagon, mul_pow, cosh_half_sq] at hf
  have he : (cosh g.e + 1) / 2 ≤ 61 / 50 := by linarith [e_cap g]
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg (cosh g.a))
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 13 / 5) (cosh_pos g.a).le).1
  nlinarith only [hf, hh]

theorem c_floor {c : ℝ} (hc : 0 ≤ c) (h : (467 / 100 : ℝ) ≤ cosh (2 * c)) :
    (1111 / 1000 : ℝ) ≤ c := by
  have he := (cosh_enclosure (1111 / 1000) (by norm_num) (by norm_num)).2
  have hs : (coshHi (1111 / 1000)) ^ 2 ≤ (567 / 200 : ℚ) := by decide +kernel
  have hs' : (coshHi (1111 / 1000) : ℝ) ^ 2 ≤ 567 / 200 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hs
  have hc₀ : cosh ((1111 / 1000 : ℚ) : ℝ) ^ 2 ≤ (567 / 200 : ℝ) :=
    ((sq_le_sq₀ (cosh_pos _).le ((cosh_pos _).le.trans he)).2 he).trans hs'
  rw [Real.cosh_two_mul, sinh_sq] at h
  have hh := (sq_le_sq₀ (cosh_pos _).le (cosh_pos c).le).1
    (hc₀.trans (show (567 / 200 : ℝ) ≤ cosh c ^ 2 by linarith only [h]))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using le_of_cosh_le hc hh

theorem input_range {r : ℝ} (g : Inputs r) :
    r ∈ Set.Icc (1292 / 1000 : ℝ) (172 / 100) := by
  constructor
  · have hcr : cosh g.c ≤ sinh r := by
      rw [g.c_eq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (tanh_lt_one g.a).le (sinh_nn g.r_nonneg)
    have hc := g.separating
    rw [cosh_two_mul, sinh_sq] at hc
    have hsle : (sinhHi (1292 / 1000) : ℝ) ^ 2 ≤ 567 / 200 := by
      have hs : sinhHi (1292 / 1000) ^ 2 ≤ (567 / 200 : ℚ) := by decide +kernel
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hs
    have hs := (sinh_enclosure (1292 / 1000) (by norm_num) (by norm_num)).2
    have hs0 : 0 ≤ sinh ((1292 / 1000 : ℚ) : ℝ) := sinh_nn (by norm_num)
    have hs' := (sq_le_sq₀ hs0 (hs0.trans hs)).2 hs
    have hcs : sinh ((1292 / 1000 : ℚ) : ℝ) ^ 2 ≤ cosh g.c ^ 2 :=
      hs'.trans (hsle.trans (by linarith only [hc]))
    have hs'' := sinh_le_sinh.mp
      (((sq_le_sq₀ hs0 (cosh_pos _).le).1 hcs).trans hcr)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hs''
  · have hc := (cosh_enclosure (172 / 100) (by norm_num) (by norm_num)).1
    have hq : 72 / 25 ≤ coshLo (172 / 100) := by decide +kernel
    have hq' : (72 / 25 : ℝ) ≤ (coshLo (172 / 100) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hq
    have hr := le_of_cosh_le (show (0 : ℝ) ≤ ((172 / 100 : ℚ) : ℝ) by norm_num)
      (g.r_cap.trans (hq'.trans hc))
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hr

theorem mul2_bound {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ A) (hB : b ≤ B) : a * b ≤ A * B :=
  mul_le_mul hA hB hb (ha.trans hA)

theorem mul3_bound {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) : a * b * c ≤ A * B * C :=
  mul2_bound (mul_nonneg ha hb) hc (mul2_bound ha hb hA hB) hC

theorem crossing_bound {b h x Bc Bs Hc Hs Xc : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hBc : cosh b ≤ Bc) (hBs : sinh b ≤ Bs) (hHc : cosh h ≤ Hc)
    (hHs : sinh h ≤ Hs) (hXc : cosh x ≤ Xc) :
    crossing b h x ≤ Bc * Hc * Xc + Bs * Hs :=
  add_le_add (mul3_bound (cosh_pos _).le (cosh_pos _).le (cosh_pos _).le hBc hHc hXc)
    (mul2_bound (sinh_nn hb) (sinh_nn hh) hBs hHs)

end Bolza.Gendulphe.Prop31.Hyperbolic
