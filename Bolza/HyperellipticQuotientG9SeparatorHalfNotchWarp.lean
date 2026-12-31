/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCutPantsHalf
public import Bolza.HyperbolicPants.PlanarNotchWarp
import all Bolza.HyperbolicPants.PlanarNotchWarp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorHalfNotchWarp

open Set
open HyperbolicPants.PlanarNotchWarp
open HyperellipticQuotientG9SeparatorCutPantsHalf

/-- The lower edge of the half after the horizontal warp. -/
def height (x : ℝ) : ℝ := notchHeight 1 x

theorem height_continuous : Continuous height := by
  unfold height notchHeight
  fun_prop

theorem height_bounds (x : ℝ) : 0 ≤ height x ∧ height x ≤ 1 / 2 := by
  unfold height notchHeight
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem height_zero_iff (x : ℝ) : height x = 0 ↔ (1 / 2 : ℝ) ≤ |x - 1| := by
  have hn : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  have h : height x ≤ 0 ↔ (1 / 2 : ℝ) ≤ |x - 1| := by
    simpa only [height, warp_axis, hn, false_or] using
      notchHeight_iff 0 x 1 le_rfl (Or.inl rfl)
  exact ⟨fun hx => h.mp (le_of_eq hx), fun hx => le_antisymm (h.mpr hx) (height_bounds x).1⟩

theorem warp_endpoints (y : ℝ) : warpX y 0 = 0 ∧ warpX y 2 = 2 := by
  unfold warpX
  constructor
  · rw [slide_outside 1 y 0 (Or.inl (by norm_num)),
      slide_outside (-1) y 0 (Or.inr (by norm_num))]
  · rw [slide_outside 1 y 2 (Or.inr (by norm_num)),
      slide_outside (-1) y 2 (Or.inr (by norm_num))]

/-- The warped half is the region above a continuous lower edge. -/
def above : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 2 ∧ height p.1 ≤ p.2 ∧ p.2 ≤ 1}

private theorem warp_horizontal_bounds (y x : ℝ) :
    warpX y x ∈ Icc (0 : ℝ) 2 ↔ x ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨h0, h2⟩ := warp_endpoints y
  change (0 ≤ warpX y x ∧ warpX y x ≤ 2) ↔ (0 ≤ x ∧ x ≤ 2)
  have hl : 0 ≤ warpX y x ↔ 0 ≤ x := calc
    _ ↔ warpX y 0 ≤ warpX y x := by rw [h0]
    _ ↔ _ := (warp_strictMono y).le_iff_le
  have hr : warpX y x ≤ 2 ↔ x ≤ 2 := calc
    _ ↔ warpX y x ≤ warpX y 2 := by rw [h2]
    _ ↔ _ := (warp_strictMono y).le_iff_le
  exact and_congr hl hr

theorem warp_mem_above (x y : ℝ) (hy : 0 ≤ y) :
    (warpX y x, y) ∈ above ↔ (x, y) ∈ half := by
  change (warpX y x ∈ Icc (0 : ℝ) 2 ∧ notchHeight 1 (warpX y x) ≤ y ∧ y ≤ 1) ↔
    (x ∈ Icc (0 : ℝ) 2 ∧ (0 ≤ y ∧ y ≤ 1) ∧ ((1 / 2 : ℝ) ≤ |x - 1| ∨ 1 / 2 ≤ y))
  rw [warp_horizontal_bounds, notchHeight_iff y x 1 hy (Or.inl rfl)]
  tauto

private def warpHalf (p : half) : above :=
  ⟨(warpX p.val.2 p.val.1, p.val.2), (warp_mem_above _ _ p.property.2.1.1).mpr p.property⟩

private theorem warpHalf_bijective : Function.Bijective warpHalf := by
  constructor
  · intro p q h
    have hx : warpX p.val.2 p.val.1 = warpX q.val.2 q.val.1 :=
      congrArg (fun r : above => r.val.1) h
    have hy : p.val.2 = q.val.2 := congrArg (fun r : above => r.val.2) h
    rw [← hy] at hx
    exact Subtype.ext (Prod.ext ((warp_strictMono p.val.2).injective hx) hy)
  · rintro ⟨⟨x, y⟩, hx, hlo, hhi⟩
    have hn : 0 ≤ y := (height_bounds x).1.trans hlo
    have hc : Continuous (warpX y) := warp_continuous.comp (continuous_id.prodMk continuous_const)
    have hsub := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) hc.continuousOn
    obtain ⟨h0, h2⟩ := warp_endpoints y
    rw [h0, h2] at hsub
    obtain ⟨z, _, hz⟩ := hsub hx
    have hm : (warpX y z, y) ∈ above := by
      rw [hz]
      exact ⟨hx, hlo, hhi⟩
    refine ⟨⟨(z, y), (warp_mem_above z y hn).mp hm⟩, Subtype.ext (Prod.ext hz rfl)⟩

/-- Move the vertical notch walls to obtain the graph region. -/
@[no_expose] def warpedHalf : half ≃ₜ above := by
  letI compactHalf : CompactSpace half := isCompact_iff_compactSpace.mp half_compact
  have hv : Continuous (fun p : half => p.val) := continuous_subtypeVal
  have hc : Continuous warpHalf := ((warp_continuous.comp hv).prodMk hv.snd).subtype_mk _
  exact (Equiv.ofBijective _ warpHalf_bijective).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem warpedHalf_val (p : half) :
    (warpedHalf p).val = (warpX p.val.2 p.val.1, p.val.2) := by
  unfold warpedHalf warpHalf
  rfl

end Bolza.HyperellipticQuotientG9SeparatorHalfNotchWarp
