/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PlanarPants

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.PlanarNotchWarp
open Set

private def flat (x : ℝ) : ℝ :=
  min (max x 0) (max 0 (2 * x - 1)) + max (min x 0) (min 0 (2 * x + 1))

private theorem flat_mono : Monotone flat := by
  intro x y h
  unfold flat
  have h₁ : 2 * x - 1 ≤ 2 * y - 1 := by linarith
  have h₂ : 2 * x + 1 ≤ 2 * y + 1 := by linarith
  exact add_le_add (min_le_min (max_le_max h le_rfl) (max_le_max le_rfl h₁))
    (max_le_max (min_le_min h le_rfl) (min_le_min le_rfl h₂))

private theorem flat_continuous : Continuous flat := by
  unfold flat
  fun_prop

private theorem flat_of_one_le {x : ℝ} (h : 1 ≤ x) : flat x = x := by
  have h₀ : 0 ≤ x := by linarith
  have h₁ : 0 ≤ 2 * x - 1 := by linarith
  have h₂ : x ≤ 2 * x - 1 := by linarith
  have h₃ : 0 ≤ 2 * x + 1 := by linarith
  simp [flat, max_eq_left h₀, max_eq_right h₁, min_eq_left h₂,
    min_eq_right h₀, min_eq_left h₃]

private theorem flat_of_le_neg_one {x : ℝ} (h : x ≤ -1) : flat x = x := by
  have h₀ : x ≤ 0 := by linarith
  have h₁ : 2 * x - 1 ≤ 0 := by linarith
  have h₂ : 2 * x + 1 ≤ x := by linarith
  have h₃ : 2 * x + 1 ≤ 0 := by linarith
  simp [flat, max_eq_right h₀, max_eq_left h₁, min_eq_left h₀,
    min_eq_right h₃, max_eq_left h₂]

private def amount (y : ℝ) : ℝ := max 0 (min y (1 / 2))

private def width (y : ℝ) : ℝ := (1 - amount y) / 2

private def slide (c y x : ℝ) : ℝ :=
  c + (1 - amount y) * (x - c) + amount y * flat (x - c)

private theorem slide_mono (c y : ℝ) : StrictMono (slide c y) := by
  have h₀ : 0 ≤ amount y := le_max_left _ _
  have h₁ : amount y ≤ 1 / 2 := max_le (by norm_num) (min_le_right _ _)
  intro x z hxz
  unfold slide
  have hdiff : x - c < z - c := sub_lt_sub_right hxz _
  have hscale : 0 < 1 - amount y := by linarith only [h₁]
  exact add_lt_add_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_left hdiff hscale) c)
    (mul_le_mul_of_nonneg_left (flat_mono hdiff.le) h₀)

private theorem slide_outside (c y x : ℝ) (hx : x ≤ c - 1 ∨ c + 1 ≤ x) :
    slide c y x = x := by
  have h : flat (x - c) = x - c := by
    rcases hx with hx | hx
    · exact flat_of_le_neg_one (by linarith)
    · exact flat_of_one_le (by linarith)
  unfold slide
  rw [h]
  ring

private theorem slide_edge (c y : ℝ) :
    slide c y (c - 1 / 2) = c - width y ∧ slide c y (c + 1 / 2) = c + width y := by
  unfold slide width
  have h₁ : c - 1 / 2 - c = -(1 / 2 : ℝ) := by ring
  have h₂ : c + 1 / 2 - c = (1 / 2 : ℝ) := by ring
  rw [h₁, h₂]
  have hn : flat (-(1 / 2 : ℝ)) = 0 := by norm_num [flat, min_def, max_def]
  have hp : flat (1 / 2 : ℝ) = 0 := by norm_num [flat, min_def, max_def]
  rw [hn, hp]
  constructor <;> ring

/-- At each height, move the walls of the two square notches inward by the prescribed amount. -/
@[no_expose] def warpX (y x : ℝ) : ℝ := slide (-1) y (slide 1 y x)

theorem warp_continuous : Continuous (fun p : ℝ × ℝ => warpX p.2 p.1) := by
  have hflat := flat_continuous
  unfold warpX slide amount
  fun_prop

theorem warp_strictMono (y : ℝ) : StrictMono (warpX y) :=
  (slide_mono (-1) y).comp (slide_mono 1 y)

theorem warp_edges (y : ℝ) : warpX y (-3) = -3 ∧ warpX y 3 = 3 := by
  constructor <;> unfold warpX
  · rw [slide_outside 1 y (-3) (Or.inl (by norm_num)),
      slide_outside (-1) y (-3) (Or.inl (by norm_num))]
  · rw [slide_outside 1 y 3 (Or.inr (by norm_num)),
      slide_outside (-1) y 3 (Or.inr (by norm_num))]

theorem warp_axis (x : ℝ) : warpX 0 x = x := by
  have ha : amount 0 = 0 := by norm_num [amount]
  unfold warpX slide
  rw [ha]
  ring

private theorem width_bounds (y : ℝ) : 1 / 4 ≤ width y ∧ width y ≤ 1 / 2 := by
  have h₀ : 0 ≤ amount y := le_max_left _ _
  have h₁ : amount y ≤ 1 / 2 := max_le (by norm_num) (min_le_right _ _)
  unfold width
  constructor <;> linarith

private theorem warp_notch_edges (y : ℝ) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    warpX y (c - 1 / 2) = c - width y ∧ warpX y (c + 1 / 2) = c + width y := by
  obtain ⟨hw₀, hw₁⟩ := width_bounds y
  rcases hc with rfl | rfl
  · unfold warpX
    rw [(slide_edge 1 y).1, (slide_edge 1 y).2,
      slide_outside (-1) y (1 - width y) (Or.inr (by linarith)),
      slide_outside (-1) y (1 + width y) (Or.inr (by linarith))]
    exact ⟨rfl, rfl⟩
  · unfold warpX
    rw [slide_outside 1 y (-1 - 1 / 2) (Or.inl (by norm_num)),
      slide_outside 1 y (-1 + 1 / 2) (Or.inl (by norm_num))]
    exact slide_edge (-1) y

private theorem warp_notch_iff (y x c : ℝ) (hc : c = 1 ∨ c = -1) :
    width y ≤ |warpX y x - c| ↔ 1 / 2 ≤ |x - c| := by
  obtain ⟨hl, hr⟩ := warp_notch_edges y c hc
  simp only [le_abs']
  have hleft : warpX y x ≤ c - width y ↔ x ≤ c - 1 / 2 := by
    rw [← hl]
    exact (warp_strictMono y).le_iff_le
  have hright : c + width y ≤ warpX y x ↔ c + 1 / 2 ≤ x := by
    rw [← hr]
    exact (warp_strictMono y).le_iff_le
  have h₁ : warpX y x - c ≤ -width y ↔ x - c ≤ -(1 / 2 : ℝ) := by
    constructor
    · intro h
      have := hleft.mp (by linarith)
      linarith
    · intro h
      have := hleft.mpr (by linarith)
      linarith
  have h₂ : width y ≤ warpX y x - c ↔ 1 / 2 ≤ x - c := by
    constructor
    · intro h
      have := hright.mp (by linarith)
      linarith
    · intro h
      have := hright.mpr (by linarith)
      linarith
  exact or_congr h₁ h₂

/-- After the horizontal warp, each notch has a continuous height function. -/
def notchHeight (c x : ℝ) : ℝ := max 0 (min (1 / 2) (1 - 2 * |x - c|))

theorem notchHeight_iff (y x c : ℝ) (hy : 0 ≤ y) (hc : c = 1 ∨ c = -1) :
    notchHeight c (warpX y x) ≤ y ↔ 1 / 2 ≤ y ∨ 1 / 2 ≤ |x - c| := by
  unfold notchHeight
  rw [max_le_iff, and_iff_right hy, min_le_iff]
  by_cases h : 1 / 2 ≤ y
  · exact ⟨fun _ => Or.inl h, fun _ => Or.inl h⟩
  · have he : amount y = y := by
      unfold amount
      rw [min_eq_left (le_of_not_ge h), max_eq_right hy]
    have hw : (1 - y) / 2 = width y := by
      unfold width
      rw [he]
    simp only [h, false_or]
    rw [← warp_notch_iff y x c hc, ← hw]
    constructor <;> intro h' <;> linarith

end Bolza.HyperbolicPants.PlanarNotchWarp
