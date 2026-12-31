/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesHalfDiskDetour
import all Bolza.G4AnnulusFiniteCrosscut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusEqualRimDetour

open Set Metric TauCeti
open G4TorusSidesCrosscutRim (Rim)
open G4TorusSidesHalfDiskDetour (exists_crosscut_on_open_side)
open G4AnnulusFiniteCrosscut (height height_right height_segment)

private theorem chord_at_height {c d : ℂ} (ℓ : ℂ →L[ℝ] ℝ) (k : ℝ)
    (hc : ℓ c = k) (hd : ℓ d = k) {z : ℂ} (hz : z ∈ range (Path.segment c d)) :
    ℓ z = k := by
  obtain ⟨t, rfl⟩ := hz
  rw [height_segment, hc, hd, sub_self, mul_zero, add_zero]

private theorem exists_detour_of_height {a b c d m : ℂ} {k : ℝ}
    (ha : a ∈ Rim) (hb : b ∈ Rim) (hab : a ≠ b) (hm : m ∈ ball (0 : ℂ) 1)
    (ℓ : ℂ →L[ℝ] ℝ) (h₀ : ℓ a = k) (h₁ : ℓ b = k) (hc : ℓ c = k) (hd : ℓ d = k)
    (hside : k < ℓ m) :
    ∃ w : Path a b, w.IsCrosscut (ball (0 : ℂ) 1) ∧
      range w ∩ range (Path.segment c d) ⊆ {a, b} := by
  obtain ⟨w, hw, hℓw⟩ := exists_crosscut_on_open_side zero_lt_one ha hb hab hm ℓ h₀ h₁ hside
  refine ⟨w, hw, ?_⟩
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  by_cases ht₀ : t = 0
  · rw [ht₀, w.source]
    exact Or.inl rfl
  by_cases ht₁ : t = 1
  · rw [ht₁, w.target]
    exact Or.inr rfl
  have htI : t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_ne t.property.1 (fun h => ht₀ h.symm), lt_of_le_of_ne t.property.2 ht₁⟩
  exact ((hℓw t htI).ne (chord_at_height ℓ k hc hd ht).symm).elim

private theorem quarter_normal_in_disk {a b : ℂ} (ha : a ∈ Rim) (hb : b ∈ Rim) :
    (1 / 4 : ℝ) • ((b - a) * Complex.I) ∈ ball (0 : ℂ) 1 := by
  have ha' : ‖a‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ha
  have hb' : ‖b‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb
  have h := norm_sub_le b a
  rw [ha', hb'] at h
  rw [mem_ball_zero_iff, norm_smul, norm_mul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  linarith only [h]

/-- If the moving crosscut has the same two rim endpoints as the fixed
chord, move its open part into one open half-disk. The endpoint order
of the fixed chord can be either orientation. -/
theorem exists_equal_rim_detour {a b c d : ℂ}
    (ha : a ∈ Rim) (hb : b ∈ Rim) (hab : a ≠ b)
    (hmarks : ({a, b} : Set ℂ) = {c, d}) :
    ∃ w : Path a b, w.IsCrosscut (ball (0 : ℂ) 1) ∧
      range w ∩ range (Path.segment c d) ⊆ {a, b} := by
  let ℓ := height a b
  have hb' : ℓ b = ℓ a := height_right hab
  have hlevel (z : ℂ) (hz : z ∈ ({c, d} : Set ℂ)) : ℓ z = ℓ a := by
    rw [← hmarks] at hz
    rcases hz with h | h
    · rw [h]
    · exact (congrArg ℓ h).trans hb'
  have hc' := hlevel c (Or.inl rfl)
  have hd' := hlevel d (Or.inr rfl)
  by_cases hz : ℓ a = 0
  · have hN : ℓ ((b - a) * Complex.I) = 1 := by
      change (((b - a)⁻¹ * ((b - a) * Complex.I))).im = 1
      rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), one_mul, Complex.I_im]
    have hside : ℓ a < ℓ ((1 / 4 : ℝ) • ((b - a) * Complex.I)) := by
      rw [hz, map_smul, smul_eq_mul, hN, mul_one]
      norm_num
    exact exists_detour_of_height ha hb hab (quarter_normal_in_disk ha hb) ℓ rfl hb' hc' hd' hside
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hside : ℓ a < ℓ 0 := by rwa [map_zero]
      exact exists_detour_of_height ha hb hab (mem_ball_self zero_lt_one) ℓ rfl hb' hc' hd' hside
    · have hside : (-ℓ) a < (-ℓ) 0 := by
        simpa only [IsNegApply.neg_apply, map_zero, neg_zero] using neg_neg_of_pos hpos
      have hneg_level (z : ℂ) (h : ℓ z = ℓ a) : (-ℓ) z = (-ℓ) a := by
        simp only [IsNegApply.neg_apply, h]
      exact exists_detour_of_height ha hb hab (mem_ball_self zero_lt_one) (-ℓ) rfl
        (hneg_level b hb') (hneg_level c hc') (hneg_level d hd') hside

end Bolza.G4AnnulusEqualRimDetour
