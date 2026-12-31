/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.CuffLength
public import Bolza.HyperbolicPants.CornerDistance

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.CuffGeodesic
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open Gluing CuffPath CuffLength CornerDistance

private theorem start_glued_dist (H : RightAngledHexagon) (i : Fin 3) :
    ∃ ε > 0, ∀ p q : Piece H, p.val ∈ H.side (cuffIndex i) →
      q.val ∈ H.side (cuffIndex i) → dist p (start H i) < ε → dist q (start H i) < ε →
      dist (left H p) (right H q) = dist p (start H i) + dist q (start H i) := by
  have he : seamIndex (i - 1) + 1 = cuffIndex i := by
    fin_cases i <;> decide +kernel
  have ho : (H.line (cuffIndex i)).Perpendicular (H.line (seamIndex (i - 1))) := by
    rw [← he]
    exact (form_comm _ _).trans (H.right_angle _)
  have hother (j : Fin 3) (hj : j ≠ i - 1) :
      (start H i).val ∉ H.side (seamIndex j) := by
    apply vertex_not_mem_side
    all_goals
      fin_cases i <;> fin_cases j <;>
        first | exact (hj (by decide +kernel)).elim | decide +kernel
  obtain ⟨ε, hε, h⟩ := corner_glued_dist H (i - 1) (cuffIndex i) (start H i)
    (start_mem_preceding H i) (H.start_mem _) ho hother
  exact ⟨ε, hε, fun p q hp hq =>
    h p q (H.side_subset_line _ hp) (H.side_subset_line _ hq)⟩

private theorem finish_glued_dist (H : RightAngledHexagon) (i : Fin 3) :
    ∃ ε > 0, ∀ p q : Piece H, p.val ∈ H.side (cuffIndex i) →
      q.val ∈ H.side (cuffIndex i) → dist p (finish H i) < ε → dist q (finish H i) < ε →
      dist (left H p) (right H q) = dist p (finish H i) + dist q (finish H i) := by
  have hother (j : Fin 3) (hj : j ≠ i) :
      (finish H i).val ∉ H.side (seamIndex j) := by
    apply vertex_not_mem_side
    all_goals
      fin_cases i <;> fin_cases j <;>
        first | exact (hj (by decide +kernel)).elim | decide +kernel
  obtain ⟨ε, hε, h⟩ := corner_glued_dist H i (cuffIndex i) (finish H i)
    (finish_mem_following H i) (H.end_mem _) (H.right_angle _) hother
  exact ⟨ε, hε, fun p q hp hq =>
    h p q (H.side_subset_line _ hp) (H.side_subset_line _ hq)⟩

private theorem half_dist_start (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval) :
    dist (half H i t) (start H i) = H.length (cuffIndex i) * (t : ℝ) := by
  calc
    dist (half H i t) (start H i) = dist (half H i t) (half H i 0) :=
      congrArg (dist (half H i t)) (half H i).source.symm
    _ = _ := by
      rw [half_dist]
      change H.length (cuffIndex i) * |(t : ℝ) - 0| = _
      rw [sub_zero, abs_of_nonneg t.property.1]

private theorem half_dist_finish (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval) :
    dist (half H i t) (finish H i) = H.length (cuffIndex i) * (1 - (t : ℝ)) := by
  calc
    dist (half H i t) (finish H i) = dist (half H i t) (half H i 1) :=
      congrArg (dist (half H i t)) (half H i).target.symm
    _ = _ := by
      rw [half_dist]
      change H.length (cuffIndex i) * |(t : ℝ) - 1| = _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.property.2)]

/-- Across the midpoint seam foot, the two halves have the distance
given by the sum of the two arclengths to that foot. -/
theorem cuff_cross_middle (H : RightAngledHexagon) (i : Fin 3) :
    ∃ r > 0, ∀ t u : unitInterval, (t : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (u : ℝ) →
      1 / 2 - (t : ℝ) < r → (u : ℝ) - 1 / 2 < r →
      dist (cuff H i t) (cuff H i u) = 2 * H.length (cuffIndex i) * ((u : ℝ) - t) := by
  obtain ⟨ε, hε, h⟩ := finish_glued_dist H i
  have hpos : 0 < 2 * H.length (cuffIndex i) := mul_pos (by norm_num) (H.length_pos _)
  refine ⟨ε / (2 * H.length (cuffIndex i)), div_pos hε hpos, ?_⟩
  intro t u ht hu ht' hu'
  let a := leftParameter t ht
  let b := unitInterval.symm (rightParameter u hu)
  have ha := half_dist_finish H i a
  have hb := half_dist_finish H i b
  change dist (half H i a) (finish H i) = H.length (cuffIndex i) * (1 - 2 * (t : ℝ)) at ha
  change dist (half H i b) (finish H i) =
    H.length (cuffIndex i) * (1 - (1 - (2 * (u : ℝ) - 1))) at hb
  rw [lt_div_iff₀ hpos] at ht' hu'
  have hnearA : dist (half H i a) (finish H i) < ε := by nlinarith only [ha, ht']
  have hnearB : dist (half H i b) (finish H i) < ε := by nlinarith only [hb, hu']
  rw [cuff_apply_left H i t ht, cuff_apply_right H i u hu]
  change dist (left H (half H i a)) (right H (half H i b)) = _
  rw [h _ _ (half_mem_side _ _ _) (half_mem_side _ _ _) hnearA hnearB, ha, hb]
  ring

/-- The end and start of the closed path also meet at a locally
minimizing perpendicular crossing. -/
theorem cuff_cross_end (H : RightAngledHexagon) (i : Fin 3) :
    ∃ r > 0, ∀ t u : unitInterval, (t : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (u : ℝ) →
      (t : ℝ) < r → 1 - (u : ℝ) < r →
      dist (cuff H i t) (cuff H i u) = 2 * H.length (cuffIndex i) * ((t : ℝ) + (1 - (u : ℝ))) := by
  obtain ⟨ε, hε, h⟩ := start_glued_dist H i
  have hpos : 0 < 2 * H.length (cuffIndex i) := mul_pos (by norm_num) (H.length_pos _)
  refine ⟨ε / (2 * H.length (cuffIndex i)), div_pos hε hpos, ?_⟩
  intro t u ht hu ht' hu'
  let a := leftParameter t ht
  let b := unitInterval.symm (rightParameter u hu)
  have ha := half_dist_start H i a
  have hb := half_dist_start H i b
  change dist (half H i a) (start H i) = H.length (cuffIndex i) * (2 * (t : ℝ)) at ha
  change dist (half H i b) (start H i) =
    H.length (cuffIndex i) * (1 - (2 * (u : ℝ) - 1)) at hb
  rw [lt_div_iff₀ hpos] at ht' hu'
  have hnearA : dist (half H i a) (start H i) < ε := by nlinarith only [ha, ht']
  have hnearB : dist (half H i b) (start H i) < ε := by nlinarith only [hb, hu']
  rw [cuff_apply_left H i t ht, cuff_apply_right H i u hu]
  change dist (left H (half H i a)) (right H (half H i b)) = _
  rw [h _ _ (half_mem_side _ _ _) (half_mem_side _ _ _) hnearA hnearB, ha, hb]
  ring

/-- Period-one parametrization of the actual closed cuff. -/
def periodicCuff (H : RightAngledHexagon) (i : Fin 3) (t : ℝ) : Pants H :=
  cuff H i ⟨Int.fract t, unitInterval.fract_mem t⟩

theorem periodicCuff_periodic (H : RightAngledHexagon) (i : Fin 3) :
    Function.Periodic (periodicCuff H i) 1 := by
  intro t
  exact congrArg (cuff H i) (Subtype.ext (Int.fract_add_one t))

theorem periodicCuff_eq (H : RightAngledHexagon) (i : Fin 3) (t : unitInterval) :
    periodicCuff H i t = cuff H i t := by
  by_cases ht : t = 1
  · subst t
    have he : (⟨Int.fract (1 : ℝ), unitInterval.fract_mem (1 : ℝ)⟩ : unitInterval) = 0 :=
      Subtype.ext Int.fract_one
    change cuff H i ⟨Int.fract (1 : ℝ), unitInterval.fract_mem (1 : ℝ)⟩ = cuff H i 1
    rw [he, (cuff H i).source, (cuff H i).target]
  · exact congrArg (cuff H i) (Subtype.ext
      (Int.fract_eq_self.mpr ⟨t.property.1, lt_of_le_of_ne t.property.2
        (fun he => ht (Subtype.ext he))⟩))

private theorem near_zero (H : RightAngledHexagon) (i : Fin 3) :
    ∃ r > 0, ∀ t u : ℝ, |t| < r → |u| < r →
      dist (periodicCuff H i t) (periodicCuff H i u) = 2 * H.length (cuffIndex i) * |t - u| := by
  obtain ⟨r, hr, hc⟩ := cuff_cross_end H i
  refine ⟨min (1 / 2) r, lt_min (by norm_num) hr, ?_⟩
  intro t u ht hu
  wlog htu : t ≤ u generalizing t u
  · rw [dist_comm, abs_sub_comm]
    exact this u t hu ht (le_of_not_ge htu)
  have ht' := abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))
  have hu' := abs_lt.mp (lt_of_lt_of_le hu (min_le_left _ _))
  have rep (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      periodicCuff H i x = cuff H i ⟨x, hx⟩ :=
    periodicCuff_eq H i ⟨x, hx⟩
  by_cases ht₀ : 0 ≤ t
  · rw [rep t ⟨ht₀, by linarith⟩, rep u ⟨ht₀.trans htu, by linarith⟩]
    exact cuff_dist_left H i ht'.2.le hu'.2.le
  have ht₀' : t < 0 := lt_of_not_ge ht₀
  rw [← periodicCuff_periodic H i t, rep (t + 1) ⟨by linarith, by linarith⟩]
  by_cases hu₀ : 0 ≤ u
  · rw [rep u ⟨hu₀, by linarith⟩, dist_comm]
    have he := hc ⟨u, hu₀, by linarith⟩ ⟨t + 1, by linarith, by linarith⟩
      hu'.2.le (by change (1 : ℝ) / 2 ≤ t + 1; linarith)
      (lt_of_le_of_lt (le_abs_self u) (lt_of_lt_of_le hu (min_le_right _ _)))
      (by
        change 1 - (t + 1) < r
        have ht'' := abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))
        linarith)
    rw [he, abs_of_nonpos (sub_nonpos.mpr htu)]
    ring
  · have hu₀' : u < 0 := lt_of_not_ge hu₀
    rw [← periodicCuff_periodic H i u, rep (u + 1) ⟨by linarith, by linarith⟩,
      cuff_dist_right H i (by change (1 : ℝ) / 2 ≤ t + 1; linarith)
        (by change (1 : ℝ) / 2 ≤ u + 1; linarith)]
    rw [show t + 1 - (u + 1) = t - u by ring]

private theorem near_middle (H : RightAngledHexagon) (i : Fin 3) :
    ∃ r > 0, ∀ t u : ℝ, |t - 1 / 2| < r → |u - 1 / 2| < r →
      dist (periodicCuff H i t) (periodicCuff H i u) = 2 * H.length (cuffIndex i) * |t - u| := by
  obtain ⟨r, hr, hc⟩ := cuff_cross_middle H i
  refine ⟨min (1 / 2) r, lt_min (by norm_num) hr, ?_⟩
  intro t u ht hu
  wlog htu : t ≤ u generalizing t u
  · rw [dist_comm, abs_sub_comm]
    exact this u t hu ht (le_of_not_ge htu)
  have ht' := abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))
  have hu' := abs_lt.mp (lt_of_lt_of_le hu (min_le_left _ _))
  let a : unitInterval := ⟨t, by constructor <;> linarith [ht'.1, ht'.2]⟩
  let b : unitInterval := ⟨u, by constructor <;> linarith [hu'.1, hu'.2]⟩
  change dist (periodicCuff H i a) (periodicCuff H i b) = _
  rw [periodicCuff_eq H i a, periodicCuff_eq H i b]
  by_cases hu₁ : u ≤ 1 / 2
  · exact cuff_dist_left H i (htu.trans hu₁) hu₁
  · have hu₂ : 1 / 2 ≤ u := (le_of_not_ge hu₁)
    by_cases ht₁ : 1 / 2 ≤ t
    · exact cuff_dist_right H i ht₁ hu₂
    · have ht'' := abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))
      have hu'' := abs_lt.mp (lt_of_lt_of_le hu (min_le_right _ _))
      rw [hc a b (le_of_not_ge ht₁) hu₂ (by change 1 / 2 - t < r; linarith [ht''.1]) hu''.2,
        abs_of_nonpos (sub_nonpos.mpr htu)]
      ring

private theorem near_inside_half (H : RightAngledHexagon) (i : Fin 3)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
    ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      dist (periodicCuff H i t) (periodicCuff H i u) = 2 * H.length (cuffIndex i) * |t - u| := by
  rcases hs₀.eq_or_lt with hs₀ | hs₀
  · subst s
    simpa only [sub_zero] using near_zero H i
  rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
  · refine ⟨min s (1 / 2 - s), lt_min hs₀ (sub_pos.mpr hs), ?_⟩
    intro t u ht hu
    have bounds (x : ℝ) (hx : |x - s| < min s (1 / 2 - s)) :
        0 ≤ x ∧ x ≤ 1 / 2 := by
      constructor
      · linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).1]
      · linarith [(abs_lt.mp (hx.trans_le (min_le_right _ _))).2]
    have ht' := bounds t ht
    have hu' := bounds u hu
    let a : unitInterval := ⟨t, ht'.1, by linarith [ht'.2]⟩
    let b : unitInterval := ⟨u, hu'.1, by linarith [hu'.2]⟩
    change dist (periodicCuff H i a) (periodicCuff H i b) = _
    rw [periodicCuff_eq H i a, periodicCuff_eq H i b]
    exact cuff_dist_left H i ht'.2 hu'.2
  · exact near_middle H i
  · refine ⟨min (s - 1 / 2) (1 - s), lt_min (sub_pos.mpr hs) (sub_pos.mpr hs₁), ?_⟩
    intro t u ht hu
    have bounds (x : ℝ) (hx : |x - s| < min (s - 1 / 2) (1 - s)) :
        1 / 2 ≤ x ∧ x ≤ 1 := by
      constructor
      · linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).1]
      · linarith [(abs_lt.mp (hx.trans_le (min_le_right _ _))).2]
    have ht' := bounds t ht
    have hu' := bounds u hu
    let a : unitInterval := ⟨t, by linarith [ht'.1], ht'.2⟩
    let b : unitInterval := ⟨u, by linarith [hu'.1], hu'.2⟩
    change dist (periodicCuff H i a) (periodicCuff H i b) = _
    rw [periodicCuff_eq H i a, periodicCuff_eq H i b]
    exact cuff_dist_right H i ht'.1 hu'.1

/-- On the periodic parameter line the cuff is locally an isometry
scaled by its full length, including at both seam feet. -/
theorem cuff_locally_geodesic (H : RightAngledHexagon) (i : Fin 3) (s : ℝ) :
    ∃ r > 0, ∀ t u : ℝ, |t - s| < r → |u - s| < r →
      dist (periodicCuff H i t) (periodicCuff H i u) =
        2 * H.length (cuffIndex i) * |t - u| := by
  obtain ⟨r, hr, hdist⟩ :=
    near_inside_half H i (Int.fract s) (Int.fract_nonneg s) (Int.fract_lt_one s)
  let m : ℤ := ⌊s⌋
  have hshift (x : ℝ) : periodicCuff H i (x - (m : ℝ)) = periodicCuff H i x :=
    congrArg (cuff H i) (Subtype.ext (Int.fract_sub_intCast x m))
  have hsub (x : ℝ) : x - (m : ℝ) - Int.fract s = x - s := by
    change x - (m : ℝ) - (s - (m : ℝ)) = x - s
    ring
  refine ⟨r, hr, fun t u ht hu => ?_⟩
  have he := hdist (t - (m : ℝ)) (u - (m : ℝ)) ((hsub t).symm ▸ ht) ((hsub u).symm ▸ hu)
  rw [hshift, hshift, show t - (m : ℝ) - (u - (m : ℝ)) = t - u by ring] at he
  exact he

end Bolza.HyperbolicPants.CuffGeodesic
