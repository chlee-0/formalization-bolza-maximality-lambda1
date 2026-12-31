/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniformizingAction
public import Bolza.WPNativeBolzaEvaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Displacement and trace for the real Möbius action on the upper half-plane.

For `g ∈ SL(2,ℝ)` and every `z ∈ ℍ`, `cosh d(z, g z) ≥ (tr g)² / 2 - 1`.
A trace of absolute value at least `2 + 2√2` therefore displaces every point
by at least the Bolza systole `2 arcosh(1 + √2)`. No Bolza group, witness
or classical input is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SystoleTrace

open Complex
open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction (nativeSL2 nativeGroup)
open WPNativeBolzaEvaluation (systole)

/-- Coordinate form of the trace bound for a real Möbius map of determinant one. -/
theorem trace_bound (a b c d : ℝ) (hdet : a * d - b * c = 1) (z : ℂ) (hy : 0 < z.im) :
    (a + d) ^ 2 / 2 - 1 ≤
      1 + dist z (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) ^ 2 /
        (2 * z.im * (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im) := by
  have hDre : ((c : ℂ) * z + d).re = c * z.re + d := by simp
  have hDim : ((c : ℂ) * z + d).im = c * z.im := by simp
  have hNre : ((a : ℂ) * z + b).re = a * z.re + b := by simp
  have hNim : ((a : ℂ) * z + b).im = a * z.im := by simp
  have hq : 0 < normSq ((c : ℂ) * z + d) := by
    rw [normSq_apply, hDre, hDim]
    rcases eq_or_ne c 0 with hc | hc
    · have hd : d ≠ 0 := by
        rintro rfl
        rw [hc] at hdet
        norm_num at hdet
      rw [hc]
      nlinarith [mul_self_pos.mpr hd]
    · nlinarith [mul_self_nonneg (c * z.re + d),
        mul_pos (mul_self_pos.mpr hc) (mul_self_pos.mpr hy.ne')]
  have hD0 : (c : ℂ) * z + d ≠ 0 := normSq_pos.mp hq
  have him : (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im =
      z.im / normSq ((c : ℂ) * z + d) := by
    rw [Complex.div_im, hNre, hNim, hDre, hDim, ← sub_div]
    congr 1
    linear_combination z.im * hdet
  have hsub : z - ((a : ℂ) * z + b) / ((c : ℂ) * z + d) =
      (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)) / ((c : ℂ) * z + d) := by
    rw [eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0]
  have hdist : dist z (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) ^ 2 =
      normSq (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)) / normSq ((c : ℂ) * z + d) := by
    rw [Complex.dist_eq, hsub, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  have hMre : (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)).re =
      z.re * (c * z.re + d) - z.im * (c * z.im) - (a * z.re + b) := by
    rw [Complex.sub_re, Complex.mul_re, hDre, hDim, hNre]
  have hMim : (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)).im =
      z.re * (c * z.im) + z.im * (c * z.re + d) - a * z.im := by
    rw [Complex.sub_im, Complex.mul_im, hDre, hDim, hNim]
  have hkey : z.im ^ 2 * ((a + d) ^ 2 - 4) ≤
      normSq (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)) := by
    rw [normSq_apply, hMre, hMim]
    have hid : (z.re * (c * z.re + d) - z.im * (c * z.im) - (a * z.re + b)) *
          (z.re * (c * z.re + d) - z.im * (c * z.im) - (a * z.re + b)) +
        (z.re * (c * z.im) + z.im * (c * z.re + d) - a * z.im) *
          (z.re * (c * z.im) + z.im * (c * z.re + d) - a * z.im) -
        z.im ^ 2 * ((a + d) ^ 2 - 4) =
        (z.re * (c * z.re + d) - z.im * (c * z.im) - (a * z.re + b) +
          2 * c * z.im ^ 2) ^ 2 := by
      linear_combination (-4 * z.im ^ 2) * hdet
    nlinarith [hid, sq_nonneg (z.re * (c * z.re + d) - z.im * (c * z.im) -
      (a * z.re + b) + 2 * c * z.im ^ 2)]
  rw [hdist, him]
  generalize normSq (z * ((c : ℂ) * z + d) - ((a : ℂ) * z + b)) = M at hkey ⊢
  generalize normSq ((c : ℂ) * z + d) = q at hq ⊢
  have hy2 : 0 < z.im ^ 2 := by positivity
  have hq0 : q ≠ 0 := hq.ne'
  have hy0 : z.im ≠ 0 := hy.ne'
  have hT : M / q / (2 * z.im * (z.im / q)) = M / (2 * z.im ^ 2) := by
    field_simp <;> ring
  rw [hT]
  have h2 : ((a + d) ^ 2 - 4) / 2 ≤ M / (2 * z.im ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hkey]
  linarith

/-- `cosh d(z, g z) ≥ (tr g)² / 2 - 1` for every `g ∈ SL(2,ℝ)` and `z ∈ ℍ`. -/
theorem trace_cosh_le (g : SL(2, ℝ)) (z : ℍ) :
    (g 0 0 + g 1 1) ^ 2 / 2 - 1 ≤ Real.cosh (dist z (nativeSL2 g z)) := by
  rw [ThinPartUniformizingAction.nativeSL2_apply]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := g.2
    rwa [Matrix.det_fin_two] at h
  have hw : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply, Algebra.algebraMap_self_apply]
  have hwim : (g • z).im = (((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1)).im := by
    rw [← hw, UpperHalfPlane.coe_im]
  rw [UpperHalfPlane.cosh_dist, hwim, hw]
  exact trace_bound _ _ _ _ hdet (z : ℂ) z.im_pos

/-- The hyperbolic cosine of the Bolza systole. -/
theorem cosh_systole : Real.cosh systole = 5 + 4 * Real.sqrt 2 := by
  have h1 : 1 ≤ 1 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg (2 : ℝ)]
  have hc : Real.cosh (Real.arcosh (1 + Real.sqrt 2)) = 1 + Real.sqrt 2 := Real.cosh_arcosh h1
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq := Real.cosh_sq (Real.arcosh (1 + Real.sqrt 2))
  unfold WPNativeBolzaEvaluation.systole
  rw [Real.cosh_two_mul]
  rw [hc] at hsq ⊢
  linear_combination (-1 : ℝ) * hsq + 2 * hs2

/-- A trace of absolute value at least `2 + 2√2` displaces every point of `ℍ`
by at least the Bolza systole. -/
theorem systole_le_of_trace (g : SL(2, ℝ)) (hg : 2 + 2 * Real.sqrt 2 ≤ |g 0 0 + g 1 1|)
    (z : ℍ) : systole ≤ dist z (nativeSL2 g z) := by
  have hc := trace_cosh_le g z
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (2 + 2 * Real.sqrt 2) ^ 2 ≤ (g 0 0 + g 1 1) ^ 2 := by
    have h0 : 0 ≤ 2 + 2 * Real.sqrt 2 := by positivity
    calc (2 + 2 * Real.sqrt 2) ^ 2 ≤ |g 0 0 + g 1 1| ^ 2 := pow_le_pow_left₀ h0 hg 2
      _ = (g 0 0 + g 1 1) ^ 2 := sq_abs _
  have hle : Real.cosh systole ≤ Real.cosh (dist z (nativeSL2 g z)) := by
    rw [cosh_systole]
    nlinarith [hc, hsq, hs2]
  rw [Real.cosh_le_cosh, abs_of_nonneg WPNativeBolzaEvaluation.systole_pos.le,
    abs_of_nonneg dist_nonneg] at hle
  exact hle

/-- For the native image of a matrix group, a trace bound on its nontrivial
motions gives the systole displacement in the form used by `S_B`. -/
theorem displacement_of_traces (Λ : Subgroup SL(2, ℝ))
    (h : ∀ γ ∈ Λ, nativeSL2 γ ≠ 1 → 2 + 2 * Real.sqrt 2 ≤ |γ 0 0 + γ 1 1|) :
    ∀ g : nativeGroup Λ, g ≠ 1 → ∀ z : ℍ, systole ≤ dist z ((g : ℍ ≃ᵢ ℍ) z) := by
  rintro ⟨g, hg⟩ hne z
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  have hne' : nativeSL2 γ ≠ 1 := fun h1 => hne (Subtype.ext h1)
  exact systole_le_of_trace γ (h γ hγ hne') z

end Bolza.SystoleTrace

#print axioms Bolza.SystoleTrace.trace_bound
#print axioms Bolza.SystoleTrace.trace_cosh_le
#print axioms Bolza.SystoleTrace.cosh_systole
#print axioms Bolza.SystoleTrace.systole_le_of_trace
#print axioms Bolza.SystoleTrace.displacement_of_traces
