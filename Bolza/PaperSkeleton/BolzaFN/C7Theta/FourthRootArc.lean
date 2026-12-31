/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.FourthRootArc

open Set Complex

private theorem axis_of_fourth_eq {z : ℂ} {v : ℝ} (hv : 0 ≤ v) (hz : z ^ 4 = (v : ℂ)) :
    z.re = 0 ∨ z.im = 0 := by
  have hs : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hv]
  have hp : (z ^ 2) ^ 2 = ((Real.sqrt v : ℝ) : ℂ) ^ 2 := by
    rw [← pow_mul, hs]
    exact hz
  have hi : (z ^ 2).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with h | h <;> rw [h] <;> simp
  have hm : z.re * z.im = 0 := by
    simp only [pow_two, Complex.mul_im] at hi
    linarith only [hi, mul_comm z.im z.re]
  exact mul_eq_zero.mp hm

private theorem norm_le_one_of_fourth_eq {z : ℂ} {v : ℝ}
    (hv : v ∈ Icc 0 1) (hz : z ^ 4 = (v : ℂ)) : ‖z‖ ≤ 1 := by
  have hp : ‖z‖ ^ 4 = v := by
    rw [← norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
  by_contra! h
  have h₁ : (1 : ℝ) ^ 4 < ‖z‖ ^ 4 := pow_lt_pow_left₀ h zero_le_one (by norm_num : (4 : ℕ) ≠ 0)
  exact (by simpa only [one_pow, hp] using h₁ : 1 < v).not_ge hv.2

/-- A continuous fourth root of a positive interval readout with endpoint
`-I` follows the whole negative imaginary unit segment. -/
theorem image_eq_segment {b : ℝ} (hb : 0 < b) {w : ℝ → ℂ} {f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 b))
    (h0 : w 0 = 0) (h1 : w b = -I)
    (hf : MapsTo f (Icc 0 b) (Icc 0 1)) (hfpos : ∀ t ∈ Ioc 0 b, 0 < f t)
    (hpow : ∀ t ∈ Icc 0 b, w t ^ 4 = (f t : ℂ)) :
    w '' Icc 0 b = (fun r : ℝ => -(r : ℂ) * I) '' Icc 0 1 := by
  let d (t : ℝ) := (w t).re ^ 2 - (w t).im ^ 2
  let y (t : ℝ) := -(w t).im
  have hsub : Ioc 0 b ⊆ Icc 0 b := fun _ ht => ⟨ht.1.le, ht.2⟩
  have hb' : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  have haxis (t : ℝ) (ht : t ∈ Icc 0 b) : (w t).re = 0 ∨ (w t).im = 0 :=
    axis_of_fourth_eq (hf ht).1 (hpow t ht)
  have hne (t : ℝ) (ht : t ∈ Ioc 0 b) : w t ≠ 0 := by
    intro h
    have he := hpow t (hsub ht)
    rw [h, zero_pow (by norm_num : (4 : ℕ) ≠ 0)] at he
    exact (hfpos t ht).ne' (Complex.ofReal_eq_zero.mp he.symm)
  have hdne (t : ℝ) (ht : t ∈ Ioc 0 b) : d t ≠ 0 := by
    intro hd
    obtain hr | hi := haxis t (hsub ht)
    · have he : (w t).im = 0 := by
        change (w t).re ^ 2 - (w t).im ^ 2 = 0 at hd
        exact sq_eq_zero_iff.mp (by rw [hr] at hd; nlinarith only [hd])
      exact hne t ht (Complex.ext hr he)
    · have he : (w t).re = 0 := by
        change (w t).re ^ 2 - (w t).im ^ 2 = 0 at hd
        exact sq_eq_zero_iff.mp (by rw [hi] at hd; nlinarith only [hd])
      exact hne t ht (Complex.ext he hi)
  have hdc : ContinuousOn d (Icc 0 b) :=
    ((Complex.continuous_re.comp_continuousOn hw).pow 2).sub
      ((Complex.continuous_im.comp_continuousOn hw).pow 2)
  have hdb : d b = -1 := by simp [d, h1]
  have hdp (t : ℝ) (ht : t ∈ Ioc 0 b) : d t < 0 := by
    by_contra! h
    obtain ⟨s, hs, hds⟩ := ((isPreconnected_Ioc.image d (hdc.mono hsub)).ordConnected.out
      (mem_image_of_mem d hb') (mem_image_of_mem d ht))
      (show 0 ∈ Icc (d b) (d t) from ⟨by rw [hdb]; norm_num, h⟩)
    exact hdne s hs hds
  have hr (t : ℝ) (ht : t ∈ Icc 0 b) : (w t).re = 0 := by
    rcases eq_or_lt_of_le ht.1 with he | he
    · simp [← he, h0]
    · apply (haxis t ht).resolve_right
      intro hi
      have h := hdp t ⟨he, ht.2⟩
      change (w t).re ^ 2 - (w t).im ^ 2 < 0 at h
      nlinarith only [h, hi, sq_nonneg ((w t).re)]
  have hyc : ContinuousOn y (Icc 0 b) := (Complex.continuous_im.comp_continuousOn hw).neg
  have hy0 : y 0 = 0 := by simp [y, h0]
  have hy1 : y b = 1 := by simp [y, h1]
  have hy (t : ℝ) (ht : t ∈ Icc 0 b) : y t ∈ Icc 0 1 := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with he | he
      · rw [← he, hy0]
      · by_contra! hn
        obtain ⟨s, hs, hs0⟩ := ((isPreconnected_Ioc.image y (hyc.mono hsub)).ordConnected.out
          (mem_image_of_mem y (show t ∈ Ioc 0 b from ⟨he, ht.2⟩)) (mem_image_of_mem y hb'))
          (show 0 ∈ Icc (y t) (y b) from ⟨hn.le, by rw [hy1]; norm_num⟩)
        exact hne s hs (Complex.ext (hr s (hsub hs)) (neg_eq_zero.mp hs0))
    · have him := Complex.abs_im_le_norm (w t)
      exact (neg_le_abs _).trans (him.trans (norm_le_one_of_fourth_eq (hf ht) (hpow t ht)))
  have he (t : ℝ) (ht : t ∈ Icc 0 b) : w t = -(y t : ℂ) * I :=
    Complex.ext (by simp [hr t ht, Complex.mul_re]) (by simp [y, Complex.mul_im])
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨y t, hy t ht, (he t ht).symm⟩
  · rintro ⟨r, hr', rfl⟩
    have hm : r ∈ Icc (y 0) (y b) := by simpa only [hy0, hy1] using hr'
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hb.le hyc hm
    exact ⟨t, ht, (he t ht).trans (congrArg (fun u : ℝ => -(u : ℂ) * I) ht')⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.FourthRootArc
