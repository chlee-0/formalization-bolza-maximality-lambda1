/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Perpendicular
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.LorentzGramSeparation

open Real HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open HyperbolicPolygons.Perpendicular
open scoped UpperHalfPlane

private theorem pairing_neg (v w : Vec) (hv : form v v ≤ 0) (hw : form w w = -1)
    (hvt : 0 < v.2.2) (hwt : 0 < w.2.2) : form v w < 0 := by
  let a := v.1 * w.1 + v.2.1 * w.2.1
  let b := v.2.2 * w.2.2
  have hs : v.1 ^ 2 + v.2.1 ^ 2 ≤ v.2.2 ^ 2 := by
    simpa only [form, pow_two, sub_nonpos] using hv
  have ht : w.1 ^ 2 + w.2.1 ^ 2 = w.2.2 ^ 2 - 1 := by
    dsimp [form] at hw
    nlinarith only [hw]
  have hprod := mul_le_mul_of_nonneg_right hs (show 0 ≤ w.1 ^ 2 + w.2.1 ^ 2 by positivity)
  rw [ht] at hprod
  have ha : a ^ 2 ≤ (v.1 ^ 2 + v.2.1 ^ 2) * (w.1 ^ 2 + w.2.1 ^ 2) := by
    dsimp [a]
    nlinarith only [sq_nonneg (v.1 * w.2.1 - v.2.1 * w.1)]
  have hb : a ^ 2 < b ^ 2 := by
    rw [ht] at ha
    dsimp [b]
    nlinarith only [ha, hprod, sq_pos_of_pos hvt]
  change a - b < 0
  by_contra! h
  have hbpos : 0 < b := mul_pos hvt hwt
  exact (not_le_of_gt hb) (by
    nlinarith only [mul_nonneg h (show 0 ≤ a + b by linarith)])

private theorem timelike_point {v : Vec} (hv : form v v < 0) (ht : 0 < v.2.2)
    (L M : GeodesicLine) (hL : form v L.outward = 0) (hM : form v M.outward = 0) :
    ∃ x : ℍ, x ∈ L.carrier ∧ x ∈ M.carrier := by
  let s := sqrt (-form v v)
  have hs : 0 < s := sqrt_pos.2 (neg_pos.mpr hv)
  have hunit : form (s⁻¹ • v) (s⁻¹ • v) = -1 := by
    have he : s ^ 2 = -form v v := sq_sqrt (neg_nonneg.mpr hv.le)
    rw [form_smul_left, form_smul_right, ← mul_assoc, ← pow_two, inv_pow, he]
    field_simp [ne_of_lt hv]
  have htime : 0 < ((s⁻¹ : ℝ) • v).2.2 := mul_pos (inv_pos.mpr hs) ht
  let x := point (s⁻¹ • v) hunit htime
  refine ⟨x, ?_, ?_⟩
  · change form (coord x) L.outward = 0
    rw [coord_point, form_smul_left, hL, mul_zero]
  · change form (coord x) M.outward = 0
    rw [coord_point, form_smul_left, hM, mul_zero]

private theorem null_partner (v : Vec) (hv : form v v = 0) (ht : 0 < v.2.2)
    (L : GeodesicLine) (hL : form v L.outward = 0) :
    ∃ w : Vec, form w w = 0 ∧ form v w = -1 ∧ form w L.outward = 0 := by
  obtain ⟨G, _, _, hG, _⟩ := geodesicLine_parametrization L
  let p := G 0
  have hp : p ∈ L.carrier := hG ▸ Set.mem_range_self 0
  let d := -form v (coord p)
  have hd : 0 < d := neg_pos.mpr (pairing_neg v (coord p) hv.le (form_coord_self p)
    ht (coord_time_pos p))
  let w := d⁻¹ • coord p - (2 * d ^ 2)⁻¹ • v
  have hvp : form v (coord p) = -d := by simp [d]
  have hpv : form (coord p) v = -d := (form_comm _ _).trans hvp
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp only [w]
    simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right,
      form_coord_self, hv, hpv, hvp]
    field_simp [hd.ne'] <;> ring
  · dsimp only [w]
    simp only [form_sub_right, form_smul_right, hv, hvp, mul_zero, sub_zero]
    field_simp [hd.ne']
  · change form (coord p) L.outward = 0 at hp
    simp [w, hp, hL]

private theorem null_approach {v w : Vec} (hv : form v v = 0) (hw : form w w = 0)
    (hvw : form v w = -1) (L : GeodesicLine) (hL : form v L.outward = 0)
    (hwL : form w L.outward = 0) {r : ℝ} (hr : 0 < r)
    (ht : 0 < v.2.2 + r * w.2.2) :
    ∃ x ∈ L.carrier, coord x = (sqrt (2 * r))⁻¹ • (v + r • w) := by
  let s := sqrt (2 * r)
  have hs : 0 < s := sqrt_pos.2 (by positivity)
  have he : s ^ 2 = 2 * r := sq_sqrt (by positivity)
  have hnorm : form (s⁻¹ • (v + r • w)) (s⁻¹ • (v + r • w)) = -1 := by
    have hwv := (form_comm w v).trans hvw
    have h : form (v + r • w) (v + r • w) = -(2 * r) := by
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hv, hw,
        hvw, hwv, mul_zero, zero_add, add_zero]
      ring
    rw [form_smul_left, form_smul_right, h, ← mul_assoc, ← pow_two, inv_pow, he]
    field_simp [hr.ne']
  have htime : 0 < ((s⁻¹ : ℝ) • (v + r • w)).2.2 := mul_pos (inv_pos.mpr hs) ht
  let x := point (s⁻¹ • (v + r • w)) hnorm htime
  have hx : coord x = s⁻¹ • (v + r • w) := coord_point _ hnorm htime
  refine ⟨x, ?_, hx⟩
  change form (coord x) L.outward = 0
  simp only [hx, form_smul_left, form_add_left, hL, hwL, mul_zero, add_zero]

private theorem null_points_close (L M : GeodesicLine) {δ : ℝ} (hδ : 0 < δ)
    {v : Vec} (hv : form v v = 0) (ht : 0 < v.2.2)
    (hL : form v L.outward = 0) (hM : form v M.outward = 0) :
    ∃ x ∈ L.carrier, ∃ y ∈ M.carrier, dist x y < δ := by
  obtain ⟨w, hw, hvw, hwL⟩ := null_partner v hv ht L hL
  obtain ⟨u, hu, hvu, huM⟩ := null_partner v hv ht M hM
  let B := 1 + |w.2.2| + |u.2.2| + |form w u|
  have hB : 0 < B := by dsimp [B]; positivity
  have hcosh : 0 < cosh δ - 1 := by
    rw [sub_pos, ← cosh_zero]
    exact cosh_strictMonoOn (le_refl 0) hδ.le hδ
  let r := min (v.2.2 / (2 * B)) ((cosh δ - 1) / B)
  have hr : 0 < r := lt_min (div_pos ht (by positivity)) (div_pos hcosh hB)
  have hrB₁ : r * B ≤ v.2.2 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (min_le_left
      (v.2.2 / (2 * B)) ((cosh δ - 1) / B))
    change r * (2 * B) ≤ v.2.2 at h
    nlinarith only [h]
  have hrB₂ : r * B ≤ cosh δ - 1 := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hwtime : -B ≤ w.2.2 := by
    dsimp [B]
    linarith [neg_abs_le w.2.2, abs_nonneg u.2.2, abs_nonneg (form w u)]
  have hutime : -B ≤ u.2.2 := by
    dsimp [B]
    linarith [neg_abs_le u.2.2, abs_nonneg w.2.2, abs_nonneg (form w u)]
  have time_pos (t : ℝ) (h : -B ≤ t) : 0 < v.2.2 + r * t := by
    nlinarith only [mul_le_mul_of_nonneg_left h hr.le, hrB₁, ht]
  obtain ⟨x, hxL, hx⟩ := null_approach hv hw hvw L hL hwL hr (time_pos _ hwtime)
  obtain ⟨y, hyM, hy⟩ := null_approach hv hu hvu M hM huM hr (time_pos _ hutime)
  refine ⟨x, hxL, y, hyM, (cosh_strictMonoOn.lt_iff_lt dist_nonneg hδ.le).mp ?_⟩
  have hform := form_coord x y
  let s := sqrt (2 * r)
  have hsq : s ^ 2 = 2 * r := sq_sqrt (by positivity)
  have hz : form (coord x) (coord y) = -1 + (r / 2) * form w u := by
    rw [hx, hy]
    have hwv := (form_comm w v).trans hvw
    change form (s⁻¹ • (v + r • w)) (s⁻¹ • (v + r • u)) = _
    have h : form (v + r • w) (v + r • u) = -2 * r + r ^ 2 * form w u := by
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, hv, hvu,
        hwv, mul_zero, zero_add, add_zero]
      ring
    rw [form_smul_left, form_smul_right, h, ← mul_assoc, ← pow_two, inv_pow, hsq]
    field_simp [hr.ne'] <;> ring
  have hbound : -B ≤ form w u := by
    dsimp [B]
    linarith [neg_abs_le (form w u), abs_nonneg w.2.2, abs_nonneg u.2.2]
  nlinarith only [hform, hz, mul_le_mul_of_nonneg_left hbound (show 0 ≤ r / 2 by positivity),
    hrB₂, hcosh]

/-- Positive separation of actual line carriers implies the strict Lorentz
Gram inequality, including the exclusion of a shared ideal point. -/
theorem ultraparallel_of_positive_separation (L M : GeodesicLine) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ L.carrier, ∀ y ∈ M.carrier, δ ≤ dist x y) : Ultraparallel L M := by
  apply (ultraparallel_iff_no_common_ray L M).mpr
  rintro ⟨v, hv, hvnorm, hvL, hvM⟩
  have hvt : v.2.2 ≠ 0 := by
    intro hz
    have he : v.1 ^ 2 + v.2.1 ^ 2 ≤ 0 := by
      simpa only [form, hz, mul_zero, sub_zero, pow_two] using hvnorm
    have hx : v.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.2.1]) (sq_nonneg _)
    have hy : v.2.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.1]) (sq_nonneg _)
    have hzpow : (2 : ℕ) ≠ 0 := by norm_num
    exact hv (Prod.ext ((pow_eq_zero_iff hzpow).mp hx) (Prod.ext ((pow_eq_zero_iff hzpow).mp hy) hz))
  let w := futureSign v • v
  have hwt : 0 < w.2.2 := by
    change 0 < futureSign v * v.2.2
    by_cases h : 0 < v.2.2
    · simpa only [futureSign, if_pos h, one_mul] using h
    · rw [futureSign, if_neg h, neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hvt)
  have hnorm : form w w = form v v := by
    dsimp only [w]
    rw [form_smul_left, form_smul_right, ← mul_assoc, ← pow_two, futureSign_sq, one_mul]
  have hL : form w L.outward = 0 := by simp [w, hvL]
  have hM : form w M.outward = 0 := by simp [w, hvM]
  rcases lt_or_eq_of_le (hnorm.trans_le hvnorm) with hneg | hzero
  · obtain ⟨x, hx, hx'⟩ := timelike_point hneg hwt L M hL hM
    exact hδ.not_ge (by simpa using hsep x hx x hx')
  · obtain ⟨x, hx, y, hy, hxy⟩ := null_points_close L M hδ hzero hwt hL hM
    exact hxy.not_ge (hsep x hx y hy)

end Bolza.PaperSkeleton.MetricPants.LorentzGramSeparation
