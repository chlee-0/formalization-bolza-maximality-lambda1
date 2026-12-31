/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-! Morera gluing across a straight seam, after flattening an open edge. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.HorizontalSeam

open Complex MeasureTheory Set Topology
open scoped Interval

private def boundaryIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
    (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

private theorem boundaryIntegral_one_side {f : ℂ → ℂ} {U : Set ℂ} {t : ℝ}
    {z w : ℂ} (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, x.im ≠ t → DifferentiableAt ℂ f x)
    (hr : Rectangle z w ⊆ U)
    (ht : t ≤ min z.im w.im ∨ max z.im w.im ≤ t) :
    boundaryIntegral f z w = 0 := by
  apply integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w ∅ countable_empty
    (hc.mono hr)
  intro x hx
  obtain ⟨hre, him⟩ := mem_reProdIm.mp hx.1
  have hxU : x ∈ U := hr (mem_reProdIm.mpr ⟨⟨hre.1.le, hre.2.le⟩, ⟨him.1.le, him.2.le⟩⟩)
  apply hd x hxU
  rcases ht with h | h
  · exact (h.trans_lt him.1).ne'
  · exact (him.2.trans_le h).ne

private theorem vertical_integrable {f : ℂ → ℂ} {z w : ℂ} {a b c : ℝ}
    (hc : ContinuousOn f (Rectangle z w)) (ha : a ∈ [[z.re, w.re]])
    (hb : b ∈ [[z.im, w.im]]) (hd : c ∈ [[z.im, w.im]]) :
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume b c := by
  have hmaps : MapsTo (fun y : ℝ => (a + y * I : ℂ)) [[b, c]] (Rectangle z w) := by
    intro y hy
    apply mem_reProdIm.mpr
    have h := uIcc_subset_uIcc hb hd hy
    simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, I_re, I_im, mul_zero, mul_one, zero_mul,
      zero_add, sub_zero, add_zero] using And.intro ha h
  exact (hc.comp (by fun_prop) hmaps).intervalIntegrable

private theorem boundaryIntegral_split {f : ℂ → ℂ} {z w : ℂ} {t : ℝ}
    (hc : ContinuousOn f (Rectangle z w)) (ht : t ∈ [[z.im, w.im]]) :
    boundaryIntegral f z w =
      boundaryIntegral f z ⟨w.re, t⟩ + boundaryIntegral f ⟨z.re, t⟩ w := by
  have hadd (a : ℝ) (ha : a ∈ [[z.re, w.re]]) :
      (∫ y : ℝ in z.im..t, f (a + y * I)) + (∫ y : ℝ in t..w.im, f (a + y * I)) =
        ∫ y : ℝ in z.im..w.im, f (a + y * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (vertical_integrable hc ha left_mem_uIcc ht) (vertical_integrable hc ha ht right_mem_uIcc)
  simp only [boundaryIntegral, ← hadd w.re right_mem_uIcc, ← hadd z.re left_mem_uIcc, smul_add]
  abel

private theorem boundaryIntegral_zero {f : ℂ → ℂ} {U : Set ℂ} {t : ℝ}
    {z w : ℂ} (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, x.im ≠ t → DifferentiableAt ℂ f x)
    (hr : Rectangle z w ⊆ U) :
    boundaryIntegral f z w = 0 := by
  by_cases ht : t ∈ [[z.im, w.im]]
  · have hl : Rectangle z ⟨w.re, t⟩ ⊆ Rectangle z w :=
      fun _ hx => mem_reProdIm.mpr
        ⟨(mem_reProdIm.mp hx).1, uIcc_subset_uIcc_left ht (mem_reProdIm.mp hx).2⟩
    have hu : Rectangle ⟨z.re, t⟩ w ⊆ Rectangle z w :=
      fun _ hx => mem_reProdIm.mpr
        ⟨(mem_reProdIm.mp hx).1, uIcc_subset_uIcc_right ht (mem_reProdIm.mp hx).2⟩
    rw [boundaryIntegral_split (hc.mono hr) ht]
    by_cases hz : z.im ≤ w.im
    · have ht' := (uIcc_of_le hz) ▸ ht
      rw [boundaryIntegral_one_side hc hd (hl.trans hr) (Or.inr (max_le ht'.1 le_rfl)),
        boundaryIntegral_one_side hc hd (hu.trans hr) (Or.inl (le_min le_rfl ht'.2)), add_zero]
    · have ht' := (uIcc_of_ge (le_of_not_ge hz)) ▸ ht
      rw [boundaryIntegral_one_side hc hd (hl.trans hr) (Or.inl (le_min ht'.2 le_rfl)),
        boundaryIntegral_one_side hc hd (hu.trans hr) (Or.inr (max_le le_rfl ht'.1)), add_zero]
  · apply boundaryIntegral_one_side hc hd hr
    change ¬ (min z.im w.im ≤ t ∧ t ≤ max z.im w.im) at ht
    by_cases h : min z.im w.im ≤ t
    · exact Or.inr (le_of_lt (lt_of_not_ge (fun h' => ht ⟨h, h'⟩)))
    · exact Or.inl (le_of_lt (lt_of_not_ge h))

theorem differentiableOn_across_horizontal {U : Set ℂ} {f : ℂ → ℂ} {t : ℝ}
    (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ t → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, hc⟩
  intro z w hrect
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  exact boundaryIntegral_zero hc hd hrect

end Bolza.R2TriangleMap.HorizontalSeam
