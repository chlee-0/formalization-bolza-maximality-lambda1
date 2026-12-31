/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverCapChartSegments
import all Bolza.G4AnnulusFiniteCrosscut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverCapChartAvoid

open Set Metric Topology
open G4AmbientCoverCapAccess (Joined)
open G4AmbientCoverCapChartSegments (joined_of_safe_chart_segment)
open G4AnnulusFiniteCrosscut (height_segment)

private theorem segment_at_start {L : ℂ →L[ℝ] ℝ} {x y : ℂ} (h : L y ≠ L x)
    {t : unitInterval} (ht : L ((Path.segment x y) t) = L x) : t = 0 := by
  rw [height_segment] at ht
  have hz : t.val * (L y - L x) = 0 := add_left_cancel (ht.trans (add_zero _).symm)
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h))

private theorem segment_at_end {L : ℂ →L[ℝ] ℝ} {x y : ℂ} (h : L y ≠ L x)
    {t : unitInterval} (ht : L ((Path.segment x y) t) = L y) : t = 1 := by
  rw [height_segment] at ht
  have hz : (t.val - 1) * (L y - L x) = 0 := by nlinarith only [ht]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h)))

private theorem left_segment {U W M : Set ℂ} (hUW : U ⊆ W) (g : U → ℂ)
    (hg : IsOpenEmbedding g) {c : ℂ} {r : ℝ} (hball : ball c r ⊆ range g)
    {x y : U} (hx : g x ∈ ball c r) (hy : g y ∈ ball c r)
    (L : ℂ →L[ℝ] ℝ) (hM : ∀ u : U, u.val ∈ M → L (g u) = L (g x))
    (hxy : L (g y) ≠ L (g x)) :
    Joined ((W \ M) ∪ {x.val}) x.val y.val := by
  apply joined_of_safe_chart_segment g hg hball hx hy
  intro t u he
  by_cases hu : u.val ∈ M
  · have ht : t = 0 := segment_at_start hxy ((congrArg L he).symm.trans (hM u hu))
    have hux : u = x := hg.injective (he.trans ((congrArg (fun j =>
      (Path.segment (g x) (g y)) j) ht).trans (Path.segment (g x) (g y)).source))
    exact Or.inr (mem_singleton_iff.mpr (congrArg Subtype.val hux))
  · exact Or.inl ⟨hUW u.property, hu⟩

private theorem right_segment {U W M : Set ℂ} (hUW : U ⊆ W) (g : U → ℂ)
    (hg : IsOpenEmbedding g) {c : ℂ} {r : ℝ} (hball : ball c r ⊆ range g)
    {v y : U} (hv : g v ∈ ball c r) (hy : g y ∈ ball c r)
    (L : ℂ →L[ℝ] ℝ) (hM : ∀ u : U, u.val ∈ M → L (g u) = L (g y))
    (hvy : L (g y) ≠ L (g v)) (hyM : y.val ∉ M) : Joined (W \ M) v.val y.val := by
  apply joined_of_safe_chart_segment g hg hball hv hy
  intro t u he
  refine ⟨hUW u.property, ?_⟩
  intro hu
  have ht : t = 1 := segment_at_end hvy ((congrArg L he).symm.trans (hM u hu))
  have huy : u = y := hg.injective (he.trans ((congrArg (fun j =>
    (Path.segment (g v) (g y)) j) ht).trans (Path.segment (g v) (g y)).target))
  rw [huy] at hu
  exact hyM hu

/-- Join the marked point to a nearby point off the trace. If its
coordinate lies on the same line, bend once through the other side
of the coordinate ball and use the checked first-meeting trimming. -/
theorem joined_off_trace_in_chart_ball {U W M : Set ℂ} (hUW : U ⊆ W)
    (g : U → ℂ) (hg : IsOpenEmbedding g) {x y : U} {r : ℝ}
    (hball : ball (g x) r ⊆ range g)
    (hx : g x ∈ ball (g x) r) (hy : g y ∈ ball (g x) r)
    (L : ℂ →L[ℝ] ℝ) (hM : ∀ u : U, u.val ∈ M → L (g u) = L (g x))
    (hbend : ∃ w ∈ ball (g x) r, L w ≠ L (g x)) (hyM : y.val ∉ M) :
    Joined ((W \ M) ∪ {x.val}) x.val y.val := by
  by_cases h : L (g y) = L (g x)
  · obtain ⟨w, hw, hne⟩ := hbend
    obtain ⟨v, hv⟩ := hball hw
    have hvB : g v ∈ ball (g x) r := by rwa [hv]
    have hvL : L (g v) ≠ L (g x) := by rwa [hv]
    have hvy : L (g y) ≠ L (g v) := fun he => hvL (he.symm.trans h)
    have hleft := left_segment hUW g hg hball hx hvB L hM hvL
    have hright := right_segment hUW g hg hball hvB hy L
      (fun u hu => (hM u hu).trans h.symm) hvy hyM
    exact hleft.trans (hright.mono subset_union_left)
  · exact left_segment hUW g hg hball hx hy L hM h

end Bolza.G4AmbientCoverCapChartAvoid
