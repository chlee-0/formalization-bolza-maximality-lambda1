/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDiskChord
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusFiniteCrosscut

open Set Metric
open G4TorusSidesCrosscutRim

private def height (c d : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((d - c)⁻¹))

private theorem height_right {c d : ℂ} (hne : c ≠ d) :
    height c d d = height c d c := by
  have h : height c d (d - c) = 0 := by
    change (((d - c)⁻¹ * (d - c))).im = 0
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), Complex.one_im]
  exact sub_eq_zero.mp ((map_sub (height c d) d c).symm.trans h)

private theorem height_segment (f : ℂ →L[ℝ] ℝ) (a b : ℂ) (t : unitInterval) :
    f ((Path.segment a b) t) = f a + t.val * (f b - f a) := by
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
  ring

private theorem point_on_line {c d w : ℂ} (hne : c ≠ d)
    (hw : height c d w = height c d c) :
    ∃ t : ℝ, w = c + (t : ℂ) * (d - c) := by
  let z := (d - c)⁻¹ * (w - c)
  have hz : z.im = 0 := by
    change height c d (w - c) = 0
    rw [map_sub, hw, sub_self]
  have he : (z.re : ℂ) = z :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hz.symm)
  refine ⟨z.re, ?_⟩
  rw [he]
  change w = c + ((d - c)⁻¹ * (w - c)) * (d - c)
  rw [mul_right_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_mul]
  abel

private theorem normSq_on_line (c u : ℂ) (t : ℝ) :
    Complex.normSq (c + (t : ℂ) * u) = Complex.normSq c +
      2 * t * (c.re * u.re + c.im * u.im) + t ^ 2 * Complex.normSq u := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem rim_points_of_height {c d w : ℂ}
    (hc : c ∈ Rim) (hd : d ∈ Rim) (hw : w ∈ Rim) (hne : c ≠ d)
    (hf : height c d w = height c d c) : w = c ∨ w = d := by
  obtain ⟨t, ht⟩ := point_on_line hne hf
  let u := d - c
  let B := c.re * u.re + c.im * u.im
  have ones (z : ℂ) (hz : z ∈ Rim) : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← dist_zero_right, mem_sphere.mp hz, one_pow]
  have hdc : c + (1 : ℂ) * u = d := by
    dsimp [u]
    rw [one_mul]
    abel
  have hD : 2 * B + Complex.normSq u = 0 := by
    have he := normSq_on_line c u 1
    change Complex.normSq (c + (1 : ℂ) * u) =
      Complex.normSq c + 2 * 1 * B + (1 : ℝ) ^ 2 * Complex.normSq u at he
    rw [hdc, ones c hc, ones d hd] at he
    linarith
  have hW : 2 * t * B + t ^ 2 * Complex.normSq u = 0 := by
    have he := normSq_on_line c u t
    change Complex.normSq (c + (t : ℂ) * u) =
      Complex.normSq c + 2 * t * B + t ^ 2 * Complex.normSq u at he
    change w = c + (t : ℂ) * u at ht
    rw [← ht, ones c hc, ones w hw] at he
    linarith
  have hprod : (t * (t - 1)) * Complex.normSq u = 0 := by
    linear_combination hW - t * hD
  have hu : Complex.normSq u ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)).ne'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hu) with h | h
  · left
    simpa only [h, Complex.ofReal_zero, zero_mul, add_zero] using ht
  · right
    have h₁ := sub_eq_zero.mp h
    rw [h₁, Complex.ofReal_one] at ht
    exact ht.trans hdc

/-- Two closed chords with different unordered pairs of rim endpoints
have at most one common point. -/
theorem chord_intersection_subsingleton {a b c d : ℂ}
    (ha : a ∈ Rim) (hb : b ∈ Rim) (hc : c ∈ Rim) (hd : d ∈ Rim)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hmarks : ({a, b} : Set ℂ) ≠ {c, d}) :
    (range (Path.segment a b) ∩ range (Path.segment c d)).Subsingleton := by
  let f := height c d
  have hline (z : ℂ) (hz : z ∈ range (Path.segment c d)) : f z = f c := by
    obtain ⟨t, rfl⟩ := hz
    rw [height_segment, show f d = f c from height_right hcd, sub_self, mul_zero, add_zero]
  intro x hx y hy
  obtain ⟨s, hs⟩ := hx.1
  obtain ⟨t, ht⟩ := hy.1
  have hs' := hline x hx.2
  have ht' := hline y hy.2
  rw [← hs, height_segment] at hs'
  rw [← ht, height_segment] at ht'
  have hne : f b ≠ f a := by
    intro h
    have ha' : f a = f c := by simpa only [h, sub_self, mul_zero, add_zero] using hs'
    have hb' : f b = f c := h.trans ha'
    rcases rim_points_of_height hc hd ha hcd ha' with h₀ | h₀ <;>
      rcases rim_points_of_height hc hd hb hcd hb' with h₁ | h₁
    · exact hab (h₀.trans h₁.symm)
    · exact hmarks (by rw [h₀, h₁])
    · exact hmarks (by rw [h₀, h₁, pair_comm])
    · exact hab (h₀.trans h₁.symm)
  have he : s.val * (f b - f a) = t.val * (f b - f a) :=
    add_left_cancel (hs'.trans ht'.symm)
  have hst : s = t := Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hne) he)
  exact hs.symm.trans ((congrArg (fun j : unitInterval => (Path.segment a b) j) hst).trans ht)

end Bolza.G4AnnulusFiniteCrosscut
