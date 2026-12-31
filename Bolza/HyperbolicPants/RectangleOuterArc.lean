/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
public import Bolza.ThinPartFermi

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.RectangleOuterArc
open Set Function
open ThinPartFermi (Plane)

/-- The rectangle's right, top, and left sides, in that order. -/
def outer (t : unitInterval) : Plane :=
  (3 - max 0 (min 6 (18 * (t : ℝ) - 6)), min 3 (9 * min (t : ℝ) (1 - t)))

theorem outer_continuous : Continuous outer := by unfold outer; fun_prop

private theorem outer_first (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 3) :
    outer t = (3, 9 * (t : ℝ)) := by
  have hx : 18 * (t : ℝ) - 6 ≤ 0 := by linarith
  have hy : (t : ℝ) ≤ 1 - t := by linarith
  have hz : 9 * (t : ℝ) ≤ 3 := by linarith
  unfold outer
  rw [min_eq_right (hx.trans (by norm_num)), max_eq_left hx, sub_zero,
    min_eq_left hy, min_eq_right hz]

private theorem outer_middle (t : unitInterval) (ha : 1 / 3 ≤ (t : ℝ))
    (hb : (t : ℝ) ≤ 2 / 3) : outer t = (9 - 18 * (t : ℝ), 3) := by
  have hx : 0 ≤ 18 * (t : ℝ) - 6 := by linarith
  have hy : 18 * (t : ℝ) - 6 ≤ 6 := by linarith
  have hz : 3 ≤ 9 * min (t : ℝ) (1 - t) := by
    have ht : (1 / 3 : ℝ) ≤ min (t : ℝ) (1 - t) := le_min ha (by linarith)
    linarith
  unfold outer
  rw [min_eq_right hy, max_eq_right hx, min_eq_left hz]
  exact Prod.ext (by ring) rfl

private theorem outer_last (t : unitInterval) (ht : 2 / 3 ≤ (t : ℝ)) :
    outer t = (-3, 9 * (1 - (t : ℝ))) := by
  have hx : 6 ≤ 18 * (t : ℝ) - 6 := by linarith
  have hy : 1 - (t : ℝ) ≤ t := by linarith
  have hz : 9 * (1 - (t : ℝ)) ≤ 3 := by linarith
  unfold outer
  rw [min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 6),
    min_eq_right hy, min_eq_right hz]
  exact Prod.ext (by norm_num) rfl

private theorem thirds (t : unitInterval) :
    (t : ℝ) ≤ 1 / 3 ∨ (1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3) ∨ 2 / 3 ≤ (t : ℝ) := by
  rcases le_total (t : ℝ) (1 / 3) with h | h
  · exact Or.inl h
  · rcases le_total (t : ℝ) (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr h')

theorem outer_start : outer 0 = (3, 0) := by
  rw [outer_first _ (by norm_num)] <;> norm_num

theorem outer_finish : outer 1 = (-3, 0) := by
  rw [outer_last _ (by norm_num)] <;> norm_num

theorem outer_injective : Injective outer := by
  intro t u h
  apply Subtype.ext
  have pieces (v : unitInterval) :
      outer v = (3, 9 * (v : ℝ)) ∨ outer v = (9 - 18 * (v : ℝ), 3) ∨
        outer v = (-3, 9 * (1 - (v : ℝ))) := by
    rcases thirds v with hv | ⟨hv, hv'⟩ | hv
    · exact Or.inl (outer_first v hv)
    · exact Or.inr (Or.inl (outer_middle v hv hv'))
    · exact Or.inr (Or.inr (outer_last v hv))
  rcases pieces t with ht | ht | ht <;>
    rcases pieces u with hu | hu | hu <;> rw [ht, hu] at h
  all_goals
    have hx := congrArg (fun p : Plane => p.1) h
    have hy := congrArg (fun p : Plane => p.2) h
    dsimp only at hx hy
    linarith

theorem outer_on_axis {t : unitInterval} (h : (outer t).2 = 0) : t = 0 ∨ t = 1 := by
  rcases thirds t with ht | ⟨ht, ht'⟩ | ht
  · rw [outer_first t ht] at h
    left
    apply Subtype.ext
    change 9 * (t : ℝ) = 0 at h
    change (t : ℝ) = 0
    linarith
  · rw [outer_middle t ht ht'] at h
    norm_num at h
  · rw [outer_last t ht] at h
    right
    apply Subtype.ext
    change 9 * (1 - (t : ℝ)) = 0 at h
    change (t : ℝ) = 1
    linarith

theorem outer_range (p : Plane) :
    p ∈ range outer ↔
      ((p.1 = -3 ∨ p.1 = 3) ∧ p.2 ∈ Icc (0 : ℝ) 3) ∨
        (p.1 ∈ Icc (-3 : ℝ) 3 ∧ p.2 = 3) := by
  constructor
  · rintro ⟨t, rfl⟩
    have ht₀ := t.property.1
    have ht₁ := t.property.2
    rcases thirds t with ht | ⟨ht, ht'⟩ | ht
    · rw [outer_first t ht]
      exact Or.inl ⟨Or.inr rfl, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
    · rw [outer_middle t ht ht']
      exact Or.inr ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, rfl⟩
    · rw [outer_last t ht]
      exact Or.inl ⟨Or.inl rfl, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  · rcases p with ⟨x, y⟩
    rintro (⟨hx | hx, hy⟩ | ⟨hx, hy⟩)
    · change x = -3 at hx
      subst x
      have hy₀ := hy.1
      have hy₁ := hy.2
      let t : unitInterval := ⟨1 - y / 9, by constructor <;> linarith⟩
      exact ⟨t, (outer_last t (by change 2 / 3 ≤ 1 - y / 9; linarith)).trans
        (Prod.ext rfl (by change 9 * (1 - (1 - y / 9)) = y; ring))⟩
    · change x = 3 at hx
      subst x
      have hy₀ := hy.1
      have hy₁ := hy.2
      let t : unitInterval := ⟨y / 9, by constructor <;> linarith⟩
      exact ⟨t, (outer_first t (by change y / 9 ≤ 1 / 3; linarith)).trans
        (Prod.ext rfl (by change 9 * (y / 9) = y; ring))⟩
    · change y = 3 at hy
      subst y
      have hx₀ := hx.1
      have hx₁ := hx.2
      let t : unitInterval := ⟨(9 - x) / 18, by constructor <;> linarith⟩
      exact ⟨t, (outer_middle t (by change 1 / 3 ≤ (9 - x) / 18; linarith)
        (by change (9 - x) / 18 ≤ 2 / 3; linarith)).trans
        (Prod.ext (by change 9 - 18 * ((9 - x) / 18) = x; ring) rfl)⟩

end Bolza.HyperbolicPants.RectangleOuterArc
