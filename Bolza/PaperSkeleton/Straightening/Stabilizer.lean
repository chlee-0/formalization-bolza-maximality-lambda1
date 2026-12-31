/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Straightening.AxisTranslations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.Stabilizer

open Set Model ClosedGeodesics ClosedGeodesicsAxis Carriers AxisTranslations
open scoped UpperHalfPlane

variable {X : Surface} {g : X.group}

theorem stabilizes_of_commutes {k : X.group} (hk : Commute k g) :
    (k : ℍ ≃ᵢ ℍ) '' carrier g = carrier g := by
  rw [← carrier_conj, hk.eq, mul_inv_cancel_right]

private theorem least_positive_shift (a : AxisData X g) :
    ∃ (k : X.group) (d : ℝ), 0 < d ∧ Shifts a k d ∧
      ∀ (j : X.group) (s : ℝ), 0 < s → Shifts a j s → d ≤ s := by
  let S : Set ℝ := {s | s ∈ Ioc (0 : ℝ) 1 ∧ ∃ k : X.group, Shifts a k s}
  have hS : S.Finite := by
    refine ((ThinPartNativeMinimum.orbit_finite X.group X.disjoint (axisLift a 0)
      (translationLength X g)).image
        (fun k : X.group => axisParameter a ((k : ℍ ≃ᵢ ℍ) (axisLift a 0)))).subset ?_
    rintro s ⟨hs, k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · change dist (axisLift a 0) ((k : ℍ ≃ᵢ ℍ) (axisLift a 0)) ≤ translationLength X g
      rw [hk 0, axisLift_dist, zero_add, zero_sub, abs_neg, abs_of_pos hs.1]
      exact mul_le_of_le_one_right a.positive.le hs.2
    · change axisParameter a ((k : ℍ ≃ᵢ ℍ) (axisLift a 0)) = s
      rw [hk 0, zero_add, axisParameter_axisLift]
  have hone : (1 : ℝ) ∈ S := ⟨⟨zero_lt_one, le_rfl⟩, g, shifts_generator a⟩
  obtain ⟨d, ⟨hd, k, hk⟩, hmin⟩ := S.exists_min_image id hS ⟨1, hone⟩
  refine ⟨k, d, hd.1, hk, fun j s hs hj => ?_⟩
  by_cases h : s ≤ 1
  · exact hmin s ⟨⟨hs, h⟩, j, hj⟩
  · exact hd.2.trans (le_of_not_ge h)

private theorem eq_zpow_of_least_shift (a : AxisData X g) {k : X.group} {d : ℝ}
    (hd : 0 < d) (hk : Shifts a k d)
    (hmin : ∀ (j : X.group) (s : ℝ), 0 < s → Shifts a j s → d ≤ s)
    (j : X.group) {s : ℝ} (hj : Shifts a j s) :
    j = k ^ (⌊s / d⌋ : ℤ) := by
  let n : ℤ := ⌊s / d⌋
  have hrem : 0 ≤ s - (n : ℝ) * d ∧ s - (n : ℝ) * d < d := by
    have h₀ := (le_div_iff₀ hd).mp (Int.floor_le (s / d))
    have h₁ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (s / d))
    change (n : ℝ) * d ≤ s at h₀
    change s < ((n : ℝ) + 1) * d at h₁
    exact ⟨by linarith, by nlinarith only [h₁]⟩
  have hp := shifts_zpow a hk n
  have hr : Shifts a (j * (k ^ n)⁻¹) (s - (n : ℝ) * d) := by
    rw [sub_eq_add_neg]
    exact shifts_mul a hj (shifts_inv a hp)
  have hzero : s - (n : ℝ) * d = 0 := by
    by_contra hn
    have hpos : 0 < s - (n : ℝ) * d := lt_of_le_of_ne hrem.1 (fun he => hn he.symm)
    exact (not_le_of_gt hrem.2) (hmin _ _ hpos hr)
  apply deck_eval_injective X (axisLift a 0)
  change (j : ℍ ≃ᵢ ℍ) (axisLift a 0) =
    ((k ^ n : X.group) : ℍ ≃ᵢ ℍ) (axisLift a 0)
  rw [hj 0, hp 0, sub_eq_zero.mp hzero]

/-- The least positive shift generates the full stabilizer and has no proper
root. The original element is a positive integral power of this generator. -/
theorem stabilizer_cyclic (a : AxisData X g) :
    ∃ k : X.group, Primitive k ∧ (∃ n : ℕ, 0 < n ∧ g = k ^ n) ∧
      ∀ j : X.group, ((j : ℍ ≃ᵢ ℍ) '' carrier g = carrier g ↔ ∃ n : ℤ, j = k ^ n) := by
  obtain ⟨k, d, hd, hk, hmin⟩ := least_positive_shift a
  have hkne : k ≠ 1 := by
    intro h
    have h₀ := hk 0
    rw [h, zero_add] at h₀
    have he : axisLift a 0 = axisLift a d := h₀
    exact hd.ne' ((axisLift_injective a he).symm)
  have hgpow := eq_zpow_of_least_shift a hd hk hmin g (shifts_generator a)
  have hn : (0 : ℤ) < ⌊1 / d⌋ := by
    apply Int.floor_pos.mpr
    exact (le_div_iff₀ hd).mpr (by simpa using hmin g 1 zero_lt_one (shifts_generator a))
  let n := (⌊1 / d⌋ : ℤ).toNat
  have hncast : (n : ℤ) = ⌊1 / d⌋ := Int.toNat_of_nonneg hn.le
  have hnpos : 0 < n := by omega
  have hgn : g = k ^ n := by
    rw [← hncast, zpow_natCast] at hgpow
    exact hgpow
  have hchar (j : X.group) :
      (j : ℍ ≃ᵢ ℍ) '' carrier g = carrier g ↔ ∃ m : ℤ, j = k ^ m := by
    rw [← axisCarrier_eq_carrier a]
    constructor
    · intro hj
      obtain ⟨s, hs⟩ := shifts_of_image_eq a j hj
      exact ⟨_, eq_zpow_of_least_shift a hd hk hmin j hs⟩
    · rintro ⟨m, rfl⟩
      exact shifts_image_eq a (shifts_zpow a hk m)
  obtain ⟨b⟩ := axisData_nonempty X k hkne
  refine ⟨k, ⟨hkne, ?_⟩, ⟨n, hnpos, hgn⟩, hchar⟩
  intro j hj
  have hc : Commute j g := by
    rw [hgn]
    exact (commutes_of_stabilizes b j hj).pow_right n
  exact (hchar j).mp (stabilizes_of_commutes hc)

end Bolza.PaperSkeleton.Straightening.Stabilizer
