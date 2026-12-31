/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineDomain
import Bolza.PaperSkeleton.BolzaFN.C7Theta.EdgeZero
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineFactors

open Set Complex Topology
open SlitAffineDomain (domain not_on_edge ne_neg_I ne_I on_edge_one on_edge_two)

def first (z : ℂ) := z / (z + I)
def second (z : ℂ) := 1 - z
def third (z : ℂ) := (1 - I) * (z + 1) / (z - I)

private theorem slit_of_obstruction {z : ℂ} (h : z.im = 0 → 0 < z.re) :
    z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases he : z.im = 0
  · exact Or.inl (h he)
  · exact Or.inr he

theorem first_mem {z : ℂ} (hz : z ∈ domain) : first z ∈ slitPlane := by
  apply slit_of_obstruction
  intro hIm
  have hd : 0 < normSq (z + I) := normSq_pos.mpr (fun he => ne_neg_I hz (eq_neg_of_add_eq_zero_left he))
  have hRe : z.re = 0 := by
    have he : (first z).im = -z.re / normSq (z + I) := by
      simp only [first, div_im, add_re, add_im, I_re, I_im, add_zero]
      congr 1 <;> ring
    rw [he, div_eq_zero_iff, or_iff_left hd.ne', neg_eq_zero] at hIm
    exact hIm
  have he : (first z).re = z.im * (z.im + 1) / normSq (z + I) := by
    simp [first, div_re, add_re, add_im, hRe]
  by_contra! hn
  have hprod : z.im * (z.im + 1) ≤ 0 := by
    rw [he, div_le_iff₀ hd, zero_mul] at hn
    exact hn
  have h₁ : -1 ≤ z.im := by
    by_contra! h
    have hp : 0 < z.im * (z.im + 1) :=
      mul_pos_of_neg_of_neg (by linarith only [h]) (by linarith only [h])
    exact hp.not_ge hprod
  have h₂ : z.im ≤ 0 := by
    by_contra! h
    have hp : 0 < z.im * (z.im + 1) := mul_pos h (by linarith only [h])
    exact hp.not_ge hprod
  apply not_on_edge hz 0
  rw [EdgeZero.edge_zero_eq]
  refine ⟨-z.im, ⟨neg_nonneg.mpr h₂, by linarith only [h₁]⟩, ?_⟩
  apply congrArg SphereMarking.lineHomeomorph
  apply congrArg ((↑) : ℂ → OnePoint ℂ)
  exact Complex.ext (by simp [Complex.mul_re, hRe]) (by simp [Complex.mul_im])

theorem second_mem {z : ℂ} (hz : z ∈ domain) : second z ∈ slitPlane := by
  apply slit_of_obstruction
  intro hIm
  have hIm' : z.im = 0 := by simpa [second, sub_im] using hIm
  by_contra! hRe
  have hx : 1 ≤ z.re := by simpa [second, sub_re, sub_nonpos] using hRe
  exact not_on_edge hz 1 (on_edge_one hIm'
    (by rw [normSq_apply, hIm']; nlinarith only [hx, sq_nonneg (z.re - 1)])
    (zero_le_one.trans hx))

private theorem third_im (z : ℂ) :
    (third z).im = (1 - normSq z) / normSq (z - I) := by
  unfold third
  rw [div_im]
  congr 1
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im,
    add_zero, sub_zero, zero_sub, normSq_apply] <;> ring

private theorem third_re (z : ℂ) :
    (third z).re = (normSq z + 2 * z.re - 2 * z.im + 1) / normSq (z - I) := by
  unfold third
  rw [div_re]
  congr 1
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im,
    add_zero, sub_zero, zero_sub, normSq_apply] <;> ring

theorem third_mem {z : ℂ} (hz : z ∈ domain) : third z ∈ slitPlane := by
  apply slit_of_obstruction
  intro hIm
  have hd : 0 < normSq (z - I) := normSq_pos.mpr (sub_ne_zero.mpr (ne_I hz))
  have hnorm : normSq z = 1 := by
    rw [third_im, div_eq_zero_iff, or_iff_left hd.ne'] at hIm
    exact (sub_eq_zero.mp hIm).symm
  by_contra! hRe
  rw [third_re, div_le_iff₀ hd, zero_mul, hnorm] at hRe
  have hsum : z.re * z.re + z.im * z.im = 1 := by rwa [normSq_apply] at hnorm
  have h₁ : -1 ≤ z.re := (abs_le.mp (abs_le_of_sq_le_sq
    (by nlinarith only [hsum, sq_nonneg z.im] : z.re ^ 2 ≤ (1 : ℝ) ^ 2) zero_le_one)).1
  have h₂ : z.im ≤ 1 := (abs_le.mp (abs_le_of_sq_le_sq
    (by nlinarith only [hsum, sq_nonneg z.re] : z.im ^ 2 ≤ (1 : ℝ) ^ 2) zero_le_one)).2
  exact not_on_edge hz 2 (on_edge_two hnorm (by linarith only [hRe, h₂])
    (by linarith only [hRe, h₁]))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineFactors
