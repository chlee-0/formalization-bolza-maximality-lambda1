/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.WPNativeBeltramiDifferential

/-! Read the Beltrami ratio from two-sided derivative stretch bounds. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCBeltramiStretch

open WPNativeBeltramiDifferential
open scoped ComplexConjugate

private theorem exists_fixed_direction {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ z : ℂ, z ≠ 0 ∧ p * conj z = z := by
  by_cases hz : 1 + p = 0
  · have he : p = -1 := by linear_combination hz
    exact ⟨Complex.I, Complex.I_ne_zero, by simp [he]⟩
  · have hmul : p * conj p = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hp]
      norm_num
    exact ⟨1 + p, hz, by rw [map_add, map_one, mul_add, mul_one, hmul, add_comm]⟩

/-- An orientation-preserving derivative with stretch ratio at most `K`
has Beltrami ratio at most `(K - 1) / (K + 1)`. A common positive scale
in the upper and lower bounds cancels. -/
theorem ratio_le_of_stretch (L : ℂ →L[ℝ] ℂ) {m M K : ℝ}
    (hdet : 0 < realDet L) (hK : 1 ≤ K) (hM : M ≤ K * m)
    (stretch : ∀ z : ℂ, m * ‖z‖ ≤ ‖L z‖ ∧ ‖L z‖ ≤ M * ‖z‖) :
    ‖antiPart L / linearPart L‖ ≤ (K - 1) / (K + 1) := by
  have hnorm : ‖antiPart L‖ < ‖linearPart L‖ := by
    rw [determinant, ← Complex.sq_norm, ← Complex.sq_norm] at hdet
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg (linearPart L)) h 2
    linarith
  have ha : linearPart L ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hnorm)
  let μ := antiPart L / linearPart L
  have hμ : antiPart L = μ * linearPart L := (div_mul_cancel₀ (antiPart L) ha).symm
  have ht : ‖μ‖ < 1 := by
    change ‖antiPart L / linearPart L‖ < 1
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha), one_mul]
    exact hnorm
  by_cases hz : μ = 0
  · change ‖μ‖ ≤ _
    rw [hz, norm_zero]
    exact div_nonneg (sub_nonneg.mpr hK) (by linarith)
  let p := μ / (‖μ‖ : ℂ)
  have hp : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg μ)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  have hμp : μ = (‖μ‖ : ℂ) * p := by
    dsimp only [p]
    have ht₀ : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [mul_comm, div_mul_cancel₀ _ ht₀]
  obtain ⟨u, hu, hpu⟩ := exists_fixed_direction hp
  obtain ⟨v, hv, hpv⟩ := exists_fixed_direction (p := -p) (by simpa only [norm_neg] using hp)
  have hPos : μ * conj u = (‖μ‖ : ℂ) * u := by
    conv_lhs => rw [hμp]
    rw [mul_assoc, hpu]
  have hNeg : μ * conj v = -(‖μ‖ : ℂ) * v := by
    rw [neg_mul] at hpv
    conv_lhs => rw [hμp]
    rw [mul_assoc, neg_eq_iff_eq_neg.mp hpv, mul_neg, neg_mul]
  have hplus : L u = linearPart L * ((1 + (‖μ‖ : ℂ)) * u) := by
    rw [decomposition, hμ, mul_right_comm μ, hPos]
    ring
  have hminus : L v = linearPart L * ((1 - (‖μ‖ : ℂ)) * v) := by
    rw [decomposition, hμ, mul_right_comm μ, hNeg]
    ring
  have hUpper := (stretch u).2
  rw [hplus, norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖μ‖),
    ← mul_assoc] at hUpper
  have hLower := (stretch v).1
  rw [hminus, norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.le), ← mul_assoc] at hLower
  have hU := le_of_mul_le_mul_right hUpper (norm_pos_iff.mpr hu)
  have hL := le_of_mul_le_mul_right hLower (norm_pos_iff.mpr hv)
  have hB := hU.trans (hM.trans (mul_le_mul_of_nonneg_left hL (zero_le_one.trans hK)))
  rw [← mul_assoc, mul_comm K ‖linearPart L‖, mul_assoc] at hB
  have hRate := le_of_mul_le_mul_left hB (norm_pos_iff.mpr ha)
  change ‖μ‖ ≤ _
  apply (le_div_iff₀ (by linarith : 0 < K + 1)).mpr
  linarith

end Bolza.PaperSkeleton.ThetaChart.QCBeltramiStretch

#print axioms Bolza.PaperSkeleton.ThetaChart.QCBeltramiStretch.ratio_le_of_stretch
