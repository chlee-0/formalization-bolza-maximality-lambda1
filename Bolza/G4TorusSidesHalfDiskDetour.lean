/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDiskChord
import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesHalfDiskDetour

open Set Metric TauCeti
open G4TorusSidesCrosscutRim
open PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)

private theorem chord_height (ℓ : ℂ →L[ℝ] ℝ) (a b : ℂ) (s : unitInterval) :
    ℓ ((Path.segment a b) s) = (1 - s.val) * ℓ a + s.val * ℓ b := by
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]

private theorem legs_meet (ℓ : ℂ →L[ℝ] ℝ) {a b m : ℂ} {c : ℝ}
    (ha : ℓ a = c) (hb : ℓ b = c) (hm : c < ℓ m) (hab : a ≠ b)
    (s t : unitInterval) (he : (Path.segment a m) s = (Path.segment m b) t) :
    (Path.segment a m) s = m := by
  have hh := congrArg ℓ he
  rw [chord_height, chord_height, ha, hb] at hh
  have hmul : s.val * (ℓ m - c) = (1 - t.val) * (ℓ m - c) := by
    nlinarith only [hh]
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr hm.ne') hmul
  have ht : 1 - s.val = t.val := by linarith only [hs]
  have he' := he
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module] at he'
  rw [ht, hs, add_comm ((1 - t.val) • m) (t.val • b)] at he'
  have hsmul : t.val • a = t.val • b := add_right_cancel he'
  have ht₀ : t.val = 0 := by
    by_contra h
    have hc := congrArg (fun w : ℂ => (t.val)⁻¹ • w) hsmul
    apply hab
    simpa only [smul_smul, inv_mul_cancel₀ h, one_smul] using hc
  exact he.trans ((congrArg (fun j => (Path.segment m b) j)
    (show t = 0 from Subtype.ext ht₀)).trans (Path.segment m b).source)

private theorem leg_in_ball {z a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ closedBall z r) (hb : b ∈ closedBall z r) (hne : a ≠ b)
    (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) :
    (Path.segment a b) s ∈ ball z r := by
  have h := (strictConvex_closedBall ℝ z r).openSegment_subset ha hb hne
  rw [interior_closedBall z hr.ne'] at h
  exact h (lineMap_mem_openSegment ℝ a b (show s.val ∈ Ioo (0 : ℝ) 1 from hs))

/-- A detour between rim marks on the threshold line stays in the
strict positive half-plane along its open part. -/
theorem exists_crosscut_on_open_side {z a b m : ℂ} {r c : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere z r) (hb : b ∈ sphere z r) (hab : a ≠ b)
    (hm : m ∈ ball z r) (ℓ : ℂ →L[ℝ] ℝ) (h₀ : ℓ a = c) (h₁ : ℓ b = c)
    (hside : c < ℓ m) :
    ∃ p : Path a b, p.IsCrosscut (ball z r) ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1, c < ℓ (p t) := by
  let P := Path.segment a m
  let Q := Path.segment m b
  have ham : a ≠ m := by
    intro he
    exact hside.ne' ((congrArg ℓ he).symm.trans h₀)
  have hmb : m ≠ b := by
    intro he
    exact hside.ne' ((congrArg ℓ he).trans h₁)
  have hi : Function.Injective (P.trans Q) := by
    apply trans_injective P Q (Path.segment_injective_of_ne ham) (Path.segment_injective_of_ne hmb)
    rintro _ ⟨s, rfl⟩ ⟨t, he⟩
    exact legs_meet ℓ h₀ h₁ hside hab s t he.symm
  have hpart (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
      (P.trans Q) t ∈ ball z r ∧ c < ℓ ((P.trans Q) t) := by
    let w := (P.trans Q) t
    change w ∈ ball z r ∧ c < ℓ w
    have hwa : w ≠ a := fun h => ht.1.ne ((hi (h.trans (P.trans Q).source.symm)).symm)
    have hwb : w ≠ b := fun h => ht.2.ne (hi (h.trans (P.trans Q).target.symm))
    have hw : w ∈ range (P.trans Q) := mem_range_self t
    rw [Path.trans_range] at hw
    rcases hw with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hs₀ : s ≠ 0 := fun h => hwa (hs.symm.trans ((congrArg (fun j => P j) h).trans P.source))
      by_cases hs₁ : s = 1
      · have he : w = m := hs.symm.trans ((congrArg (fun j => P j) hs₁).trans P.target)
        rw [he]
        exact ⟨hm, hside⟩
      have hsI : s ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne s.property.1 (fun h => hs₀ h.symm), lt_of_le_of_ne s.property.2 hs₁⟩
      rw [← hs]
      refine ⟨leg_in_ball hr (sphere_subset_closedBall ha) (ball_subset_closedBall hm) ham s hsI, ?_⟩
      change c < ℓ ((Path.segment a m) s)
      rw [chord_height, h₀]
      have hp : 0 < s.val * (ℓ m - c) :=
        mul_pos (show 0 < s.val from hsI.1) (sub_pos.mpr hside)
      nlinarith only [hp]
    · have hs₁ : s ≠ 1 := fun h => hwb (hs.symm.trans ((congrArg (fun j => Q j) h).trans Q.target))
      by_cases hs₀ : s = 0
      · have he : w = m := hs.symm.trans ((congrArg (fun j => Q j) hs₀).trans Q.source)
        rw [he]
        exact ⟨hm, hside⟩
      have hsI : s ∈ Ioo (0 : unitInterval) 1 :=
        ⟨lt_of_le_of_ne s.property.1 (fun h => hs₀ h.symm), lt_of_le_of_ne s.property.2 hs₁⟩
      rw [← hs]
      refine ⟨leg_in_ball hr (ball_subset_closedBall hm) (sphere_subset_closedBall hb) hmb s hsI, ?_⟩
      change c < ℓ ((Path.segment m b) s)
      rw [chord_height, h₁]
      have hp : 0 < (1 - s.val) * (ℓ m - c) :=
        mul_pos (sub_pos.mpr (show s.val < 1 from hsI.2)) (sub_pos.mpr hside)
      nlinarith only [hp]
  refine ⟨P.trans Q, Path.isCrosscut_def.mpr ?_, fun t ht => (hpart t ht).2⟩
  rw [frontier_ball z hr.ne']
  exact ⟨hi, ha, hb, fun t ht => (hpart t ht).1⟩

end Bolza.G4TorusSidesHalfDiskDetour
