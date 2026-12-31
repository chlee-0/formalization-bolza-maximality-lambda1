/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The energy estimate in the proof of the theta WP proposition: the shear of the twist map changes the distortion integral by at most `(8.2 + 25 q) S₂`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistEnergy

open MeasureTheory Set

/-- The distortion of the real matrix with rows `(a, b)`, `(c, d)`. -/
def matrixDistortion (a b c d : ℝ) : ℝ := (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (a * d - b * c)) / (4 * (a * d - b * c))

/-- `matrixDistortion` is `|B|² / (|A|² - |B|²)` for the Wirtinger parts `A`, `B` of the matrix. -/
theorem matrixDistortion_eq (a b c d : ℝ) :
    matrixDistortion a b c d = (((a - d) / 2) ^ 2 + ((c + b) / 2) ^ 2) / ((((a + d) / 2) ^ 2 + ((c - b) / 2) ^ 2) - (((a - d) / 2) ^ 2 + ((c + b) / 2) ^ 2)) := by
  have e : (((a + d) / 2) ^ 2 + ((c - b) / 2) ^ 2) - (((a - d) / 2) ^ 2 + ((c + b) / 2) ^ 2) = a * d - b * c := by ring
  have f : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (a * d - b * c) = 4 * (((a - d) / 2) ^ 2 + ((c + b) / 2) ^ 2) := by ring
  rw [e, matrixDistortion, f, mul_div_mul_left _ _ (by norm_num)]

theorem matrixDistortion_nonneg {a b c d : ℝ} (h : 0 < a * d - b * c) : 0 ≤ matrixDistortion a b c d :=
  div_nonneg (by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]) (by linarith)

/-- The terms linear in the shear cancel. The matrix `A S_t` has the columns `A e₁`, `t A e₁ + A e₂`. -/
theorem shear_average {a b c d : ℝ} (h : 0 < a * d - b * c) (t : ℝ) :
    (matrixDistortion a (t * a + b) c (t * c + d) + matrixDistortion a (-t * a + b) c (-t * c + d)) / 2
      = matrixDistortion a b c d + t ^ 2 / 4 * ((a ^ 2 + c ^ 2) / (a * d - b * c)) := by
  have e1 : a * (t * c + d) - (t * a + b) * c = a * d - b * c := by ring
  have e2 : a * (-t * c + d) - (-t * a + b) * c = a * d - b * c := by ring
  rw [matrixDistortion, matrixDistortion, matrixDistortion, e1, e2]
  field_simp
  ring

/-- The bound of the text after Cauchy--Schwarz. -/
theorem column_le {a b c d : ℝ} (h : 0 < a * d - b * c) :
    (a ^ 2 + c ^ 2) / (a * d - b * c) ≤ 11 / 10 * (1 + matrixDistortion a b c d) + 11 * matrixDistortion a b c d := by
  set D := a * d - b * c with hD
  set m := matrixDistortion a b c d with hm
  have m0 : 0 ≤ m := matrixDistortion_nonneg h
  have e : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (4 * m + 2) * D := by rw [hm, matrixDistortion, ← hD]; field_simp; ring
  set x := (a ^ 2 + c ^ 2) / D with hx
  have ex : a ^ 2 + c ^ 2 = x * D := by rw [hx]; field_simp
  have k : D ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by rw [hD]; nlinarith [sq_nonneg (a * b + c * d)]
  have e' : b ^ 2 + d ^ 2 = (4 * m + 2 - x) * D := by linarith
  rw [ex, e'] at k
  have q : 1 ≤ x * (4 * m + 2 - x) := by
    have := (mul_le_mul_iff_left₀ (pow_pos h 2)).mp (show 1 * D ^ 2 ≤ x * (4 * m + 2 - x) * D ^ 2 by linarith)
    exact this
  by_contra! hc
  nlinarith [sq_nonneg (1 / 10 - 99 / 10 * m), mul_pos (sub_pos.mpr hc) (sub_pos.mpr hc)]

/-- The two points of a collar that the reflection exchanges. -/
theorem pair_le {a b c d : ℝ} (h : 0 < a * d - b * c) (t : ℝ) :
    matrixDistortion a (t * a + b) c (t * c + d) + matrixDistortion a (-t * a + b) c (-t * c + d)
      ≤ 2 * (matrixDistortion a b c d + t ^ 2 / 4 * (11 / 10 * (1 + matrixDistortion a b c d) + 11 * matrixDistortion a b c d)) := by
  have := shear_average h t
  have := mul_le_mul_of_nonneg_left (column_le h) (show 0 ≤ t ^ 2 / 4 by positivity)
  linarith

/-- One collar: `σ` is the reflection, `δ` the distortion of `L`, `ε` the distortion of `L ∘ T`, both on the intermediate surface. -/
theorem collar_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {σ : X → X} (hσ : MeasurePreserving σ ν ν) {δ ε : X → ℝ}
    (hδ : Integrable δ ν) (hε : Integrable ε ν) (t : ℝ) (h : ∀ᵐ x ∂ν, ε x + ε (σ x) ≤ 2 * (δ x + t ^ 2 / 4 * (11 / 10 * (1 + δ x) + 11 * δ x))) :
    ∫ x, ε x ∂ν ≤ ∫ x, δ x ∂ν + t ^ 2 / 4 * (11 / 10 * ν.real univ + 121 / 10 * ∫ x, δ x ∂ν) := by
  have hs : Integrable (fun x => ε (σ x)) ν := hσ.integrable_comp_of_integrable hε
  have es : ∫ x, ε (σ x) ∂ν = ∫ x, ε x ∂ν := by
    have := integral_map (μ := ν) hσ.aemeasurable (f := ε) (by rw [hσ.map_eq]; exact hε.aestronglyMeasurable)
    rw [hσ.map_eq] at this; exact this.symm
  have hr : Integrable (fun x => (2 * (1 + t ^ 2 / 4 * (121 / 10))) * δ x + 2 * (t ^ 2 / 4) * (11 / 10)) ν := (hδ.const_mul _).add (integrable_const _)
  have := integral_mono_ae (hε.add hs) hr (h.mono fun x hx => by simp only [Pi.add_apply]; linarith)
  simp only [Pi.add_apply] at this
  rw [integral_add hε hs, es, integral_add (hδ.const_mul _) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul] at this
  linarith

/-- The last line of the proof: the maximum is at `q = 113/3000`. -/
theorem scalar_lt {q S : ℝ} (hq : 0 ≤ q) (h : q + 8 * S < 1 / 12) : q + (8.2 + 25 * q) * S < 0.09 := by
  nlinarith [sq_nonneg (q - 113 / 3000), mul_lt_mul_of_pos_left (show S < (1 / 12 - q) / 8 by linarith) (show 0 < 8.2 + 25 * q by linarith)]

/-- **The energy estimate of the theta WP proposition.** `C i` are the disjoint collars of area at most `3.64`, `b i` the shear, `Δ i` the change of the twist ratio.
`δ` is the distortion of `L` with integral at most `q`. `ε` is the distortion of `L ∘ T` at the point of the intermediate surface. -/
theorem energy_lt {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {C : Fin 3 → Set X} (hC : ∀ i, MeasurableSet (C i))
    (disj : Pairwise fun i j => Disjoint (C i) (C j)) (area : ∀ i, ν.real (C i) ≤ 3.64) {σ : Fin 3 → X → X}
    (hσ : ∀ i, MeasurePreserving (σ i) (ν.restrict (C i)) (ν.restrict (C i))) {δ ε : X → ℝ} (hδ : Integrable δ ν) (hε : Integrable ε ν) (h0 : ∀ᵐ x ∂ν, 0 ≤ δ x)
    {b Δ : Fin 3 → ℝ} (hb : ∀ i, |b i| / 2 ≤ 1.43 * |Δ i|) (off : ∀ᵐ x ∂ν, x ∉ ⋃ i, C i → ε x = δ x)
    (pair : ∀ i, ∀ᵐ x ∂ν.restrict (C i), ε x + ε (σ i x) ≤ 2 * (δ x + b i ^ 2 / 4 * (11 / 10 * (1 + δ x) + 11 * δ x)))
    {q : ℝ} (hq : ∫ x, δ x ∂ν ≤ q) (test : q + 8 * ∑ i, Δ i ^ 2 < 1 / 12) : ∫ x, ε x ∂ν < 0.09 := by
  have hU : MeasurableSet (⋃ i, C i) := .iUnion hC
  have q0 : 0 ≤ q := (integral_nonneg_of_ae h0).trans hq
  have part (f : X → ℝ) (hf : Integrable f ν) : ∫ x, f x ∂ν = (∑ i, ∫ x in C i, f x ∂ν) + ∫ x in (⋃ i, C i)ᶜ, f x ∂ν := by
    rw [← integral_add_compl hU hf, integral_iUnion_fintype hC disj fun i => hf.integrableOn]
  have e0 : ∫ x in (⋃ i, C i)ᶜ, ε x ∂ν = ∫ x in (⋃ i, C i)ᶜ, δ x ∂ν := setIntegral_congr_ae hU.compl (off.mono fun x hx h => hx h)
  have one (i : Fin 3) : ∫ x in C i, ε x ∂ν ≤ ∫ x in C i, δ x ∂ν + (8.2 + 25 * q) * Δ i ^ 2 := by
    have a := collar_le (hσ i) hδ.integrableOn hε.integrableOn (b i) (pair i)
    rw [measureReal_restrict_apply_univ] at a
    have c1 : b i ^ 2 / 4 ≤ 2.0449 * Δ i ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hb i) 2
      rw [div_pow, mul_pow, sq_abs, sq_abs] at this; linarith
    have c2 : ∫ x in C i, δ x ∂ν ≤ q := (setIntegral_le_integral hδ h0).trans hq
    have c3 : 0 ≤ ∫ x in C i, δ x ∂ν := integral_nonneg_of_ae (ae_restrict_of_ae h0)
    have c4 : 11 / 10 * ν.real (C i) + 121 / 10 * ∫ x in C i, δ x ∂ν ≤ 4.004 + 12.1 * q := by linarith [area i]
    have c5 := mul_le_mul c1 c4 (by positivity) (by positivity)
    nlinarith [mul_nonneg q0 (sq_nonneg (Δ i)), sq_nonneg (Δ i)]
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  have := scalar_lt q0 test
  rw [part ε hε, e0]
  linarith [part δ hδ]

end Bolza.PaperSkeleton.IntegratedChart.TwistEnergy

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.matrixDistortion_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.shear_average
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.column_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.pair_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.collar_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.scalar_lt
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistEnergy.energy_lt
