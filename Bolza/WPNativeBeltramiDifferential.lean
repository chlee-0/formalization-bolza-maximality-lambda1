/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Bolza.WPNativeBeltramiDifferential
open Complex
open scoped ComplexConjugate
local notation "V" => ℂ →L[ℝ] ℂ

def linearPart (L : V) : ℂ := (L 1 - I * L I) / 2
def antiPart (L : V) : ℂ := (L 1 + I * L I) / 2
def realDet (L : V) : ℝ := L.toLinearMap.det

theorem decomposition (L : V) (z : ℂ) :
    L z = linearPart L * z + antiPart L * conj z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.real_smul]
  have hL : L z = z.re • L 1 + z.im • L I := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [hL]
  apply Complex.ext <;> simp [linearPart, antiPart, Complex.real_smul, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem real_matrix (L : V) :
    L.toLinearMap.toMatrix basisOneI basisOneI =
      !![(L 1).re, (L I).re; (L 1).im, (L I).im] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

theorem determinant (L : V) :
    realDet L = normSq (linearPart L) - normSq (antiPart L) := by
  rw [realDet, ← LinearMap.det_toMatrix basisOneI, real_matrix, Matrix.det_fin_two]
  simp [linearPart, antiPart, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  ring

theorem beltrami_determinant (L : V) (μ : ℂ) (h : antiPart L = μ * linearPart L) :
    realDet L = (1 - normSq μ) * normSq (linearPart L) := by
  rw [determinant, h, normSq_mul]
  ring

theorem zero_branch (L : V) (μ : ℂ) (h : antiPart L = μ * linearPart L)
    (ha : linearPart L = 0) : L = 0 := by
  ext z
  rw [decomposition, ha, h, ha]
  simp

theorem upper_bound (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k) (z : ℂ) :
    ‖L z‖ ≤ (1 + k) * ‖linearPart L‖ * ‖z‖ := by
  calc
    ‖L z‖ = ‖linearPart L * z + μ * linearPart L * conj z‖ := by rw [decomposition, h]
    _ ≤ ‖linearPart L * z‖ + ‖μ * linearPart L * conj z‖ := norm_add_le _ _
    _ = (1 + ‖μ‖) * ‖linearPart L‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_mul, norm_conj]; ring
    _ ≤ (1 + k) * ‖linearPart L‖ * ‖z‖ := by gcongr

theorem lower_bound (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k) (z : ℂ) :
    (1 - k) * ‖linearPart L‖ * ‖z‖ ≤ ‖L z‖ := by
  have hn : ‖linearPart L * z‖ ≤ ‖L z‖ + ‖antiPart L * conj z‖ := by
    calc
      _ = ‖L z - antiPart L * conj z‖ := by rw [decomposition]; ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, h, norm_mul, norm_mul, norm_conj] at hn
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hμ (norm_nonneg (linearPart L))) (norm_nonneg z)
  nlinarith

theorem determinant_pos (L : V) (μ : ℂ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ < 1) (ha : linearPart L ≠ 0) :
    0 < realDet L := by
  rw [beltrami_determinant L μ h]
  apply mul_pos
  · rw [← Complex.sq_norm]
    nlinarith [norm_nonneg μ]
  · exact Complex.normSq_pos.mpr ha

theorem beltrami_injective (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) : Function.Injective L := by
  intro z w he
  have hh := lower_bound L μ k h hμ (z-w)
  rw [map_sub, he, sub_self, norm_zero] at hh
  have hp : 0 < (1-k) * ‖linearPart L‖ := mul_pos (sub_pos.mpr hk) (norm_pos_iff.mpr ha)
  have hz : ‖z-w‖ = 0 := by nlinarith [norm_nonneg (z-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem beltrami_bijective (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) : Function.Bijective L :=
  ⟨beltrami_injective L μ k h hμ hk ha,
    LinearMap.injective_iff_surjective.mp (beltrami_injective L μ k h hμ hk ha)⟩

def beltramiEquiv (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective L.toLinearMap (beltrami_bijective L μ k h hμ hk ha)).toContinuousLinearEquiv

theorem equiv_apply (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) (z : ℂ) :
    beltramiEquiv L μ k h hμ hk ha z = L z := rfl

theorem inverse_bound (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) (w : ℂ) :
    ‖(beltramiEquiv L μ k h hμ hk ha).symm w‖ ≤ ‖w‖ / ((1-k) * ‖linearPart L‖) := by
  have hp : 0 < (1-k) * ‖linearPart L‖ := mul_pos (sub_pos.mpr hk) (norm_pos_iff.mpr ha)
  apply (le_div_iff₀ hp).mpr
  have hh := lower_bound L μ k h hμ ((beltramiEquiv L μ k h hμ hk ha).symm w)
  change _ ≤ ‖beltramiEquiv L μ k h hμ hk ha ((beltramiEquiv L μ k h hμ hk ha).symm w)‖ at hh
  rw [ContinuousLinearEquiv.apply_symm_apply] at hh
  nlinarith

theorem derivative_decomposition (f : ℂ → ℂ) (z : ℂ) (L : V)
    (hf : HasFDerivAt f L z) (v : ℂ) :
    fderiv ℝ f z v = linearPart L * v + antiPart L * conj v := by
  rw [hf.fderiv]
  exact decomposition L v
theorem coefficients_unique (L : V) (a b : ℂ)
    (h : ∀ z, L z = a*z + b*conj z) : linearPart L = a ∧ antiPart L = b := by
  have h1 := h 1
  have hI := h I
  constructor <;> apply Complex.ext <;> simp [linearPart, antiPart, h1, hI] <;> ring

theorem equiv_left_inverse (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) (z : ℂ) :
    (beltramiEquiv L μ k h hμ hk ha).symm (L z) = z := by
  rw [← equiv_apply L μ k h hμ hk ha z]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem equiv_right_inverse (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) (w : ℂ) :
    L ((beltramiEquiv L μ k h hμ hk ha).symm w) = w := by
  rw [← equiv_apply L μ k h hμ hk ha]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem inverse_opNorm (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k)
    (hk : k < 1) (ha : linearPart L ≠ 0) :
    ‖(beltramiEquiv L μ k h hμ hk ha).symm.toContinuousLinearMap‖ ≤
      1 / ((1-k) * ‖linearPart L‖) := by
  have hp : 0 < (1-k) * ‖linearPart L‖ := mul_pos (sub_pos.mpr hk) (norm_pos_iff.mpr ha)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖(beltramiEquiv L μ k h hμ hk ha).symm w‖ ≤ (1 / ((1-k) * ‖linearPart L‖)) * ‖w‖
  have hh := inverse_bound L μ k h hμ hk ha w
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh

theorem zero_iff_linearPart_zero (L : V) (μ : ℂ) (h : antiPart L = μ * linearPart L) :
    L = 0 ↔ linearPart L = 0 := by
  constructor
  · intro hL
    simp [hL, linearPart]
  · exact zero_branch L μ h

theorem derivative_determinant (f : ℂ → ℂ) (z : ℂ) (L : V)
    (hf : HasFDerivAt f L z) :
    (fderiv ℝ f z).toLinearMap.det = normSq (linearPart L) - normSq (antiPart L) := by
  rw [hf.fderiv]
  exact determinant L

theorem zero_or_positive (L : V) (μ : ℂ) (k : ℝ)
    (h : antiPart L = μ * linearPart L) (hμ : ‖μ‖ ≤ k) (hk : k < 1) :
    L = 0 ∨ 0 < realDet L := by
  by_cases ha : linearPart L = 0
  · exact Or.inl (zero_branch L μ h ha)
  · exact Or.inr (determinant_pos L μ h (hμ.trans_lt hk) ha)

def antiLinearMap (μ : ℂ) : V := μ • Complex.conjCLE.toContinuousLinearMap

theorem antiLinearMap_apply (μ z : ℂ) : antiLinearMap μ z = μ * conj z := rfl

theorem antiLinearMap_linearPart (μ : ℂ) : linearPart (antiLinearMap μ) = 0 := by
  have h := coefficients_unique (antiLinearMap μ) 0 μ (by intro z; simp [antiLinearMap_apply])
  exact h.1

theorem antiLinearMap_antiPart (μ : ℂ) : antiPart (antiLinearMap μ) = μ := by
  have h := coefficients_unique (antiLinearMap μ) 0 μ (by intro z; simp [antiLinearMap_apply])
  exact h.2

theorem antiLinearMap_determinant (μ : ℂ) : realDet (antiLinearMap μ) = -normSq μ := by
  rw [determinant, antiLinearMap_linearPart, antiLinearMap_antiPart]
  simp

end Bolza.WPNativeBeltramiDifferential

run_cmd do
  for n in [
      ``Bolza.WPNativeBeltramiDifferential.linearPart,
      ``Bolza.WPNativeBeltramiDifferential.antiPart,
      ``Bolza.WPNativeBeltramiDifferential.realDet,
      ``Bolza.WPNativeBeltramiDifferential.decomposition,
      ``Bolza.WPNativeBeltramiDifferential.real_matrix,
      ``Bolza.WPNativeBeltramiDifferential.determinant,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_determinant,
      ``Bolza.WPNativeBeltramiDifferential.zero_branch,
      ``Bolza.WPNativeBeltramiDifferential.upper_bound,
      ``Bolza.WPNativeBeltramiDifferential.lower_bound,
      ``Bolza.WPNativeBeltramiDifferential.determinant_pos,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_injective,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_bijective,
      ``Bolza.WPNativeBeltramiDifferential.beltramiEquiv,
      ``Bolza.WPNativeBeltramiDifferential.equiv_apply,
      ``Bolza.WPNativeBeltramiDifferential.inverse_bound,
      ``Bolza.WPNativeBeltramiDifferential.derivative_decomposition,
      ``Bolza.WPNativeBeltramiDifferential.coefficients_unique,
      ``Bolza.WPNativeBeltramiDifferential.equiv_left_inverse,
      ``Bolza.WPNativeBeltramiDifferential.equiv_right_inverse,
      ``Bolza.WPNativeBeltramiDifferential.inverse_opNorm,
      ``Bolza.WPNativeBeltramiDifferential.zero_iff_linearPart_zero,
      ``Bolza.WPNativeBeltramiDifferential.derivative_determinant,
      ``Bolza.WPNativeBeltramiDifferential.zero_or_positive,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_apply,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_linearPart,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_antiPart,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_determinant] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeBeltramiDifferential.linearPart
#print axioms Bolza.WPNativeBeltramiDifferential.linearPart
#print Bolza.WPNativeBeltramiDifferential.antiPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiPart
#print Bolza.WPNativeBeltramiDifferential.realDet
#print axioms Bolza.WPNativeBeltramiDifferential.realDet
#print Bolza.WPNativeBeltramiDifferential.decomposition
#print axioms Bolza.WPNativeBeltramiDifferential.decomposition
#print Bolza.WPNativeBeltramiDifferential.real_matrix
#print axioms Bolza.WPNativeBeltramiDifferential.real_matrix
#print Bolza.WPNativeBeltramiDifferential.determinant
#print axioms Bolza.WPNativeBeltramiDifferential.determinant
#print Bolza.WPNativeBeltramiDifferential.beltrami_determinant
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_determinant
#print Bolza.WPNativeBeltramiDifferential.zero_branch
#print axioms Bolza.WPNativeBeltramiDifferential.zero_branch
#print Bolza.WPNativeBeltramiDifferential.upper_bound
#print axioms Bolza.WPNativeBeltramiDifferential.upper_bound
#print Bolza.WPNativeBeltramiDifferential.lower_bound
#print axioms Bolza.WPNativeBeltramiDifferential.lower_bound
#print Bolza.WPNativeBeltramiDifferential.determinant_pos
#print axioms Bolza.WPNativeBeltramiDifferential.determinant_pos
#print Bolza.WPNativeBeltramiDifferential.beltrami_injective
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_injective
#print Bolza.WPNativeBeltramiDifferential.beltrami_bijective
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_bijective
#print Bolza.WPNativeBeltramiDifferential.beltramiEquiv
#print axioms Bolza.WPNativeBeltramiDifferential.beltramiEquiv
#print Bolza.WPNativeBeltramiDifferential.equiv_apply
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_apply
#print Bolza.WPNativeBeltramiDifferential.inverse_bound
#print axioms Bolza.WPNativeBeltramiDifferential.inverse_bound
#print Bolza.WPNativeBeltramiDifferential.derivative_decomposition
#print axioms Bolza.WPNativeBeltramiDifferential.derivative_decomposition
#print Bolza.WPNativeBeltramiDifferential.coefficients_unique
#print axioms Bolza.WPNativeBeltramiDifferential.coefficients_unique
#print Bolza.WPNativeBeltramiDifferential.equiv_left_inverse
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_left_inverse
#print Bolza.WPNativeBeltramiDifferential.equiv_right_inverse
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_right_inverse
#print Bolza.WPNativeBeltramiDifferential.inverse_opNorm
#print axioms Bolza.WPNativeBeltramiDifferential.inverse_opNorm
#print Bolza.WPNativeBeltramiDifferential.zero_iff_linearPart_zero
#print axioms Bolza.WPNativeBeltramiDifferential.zero_iff_linearPart_zero
#print Bolza.WPNativeBeltramiDifferential.derivative_determinant
#print axioms Bolza.WPNativeBeltramiDifferential.derivative_determinant
#print Bolza.WPNativeBeltramiDifferential.zero_or_positive
#print axioms Bolza.WPNativeBeltramiDifferential.zero_or_positive
#print Bolza.WPNativeBeltramiDifferential.antiLinearMap
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap
#print Bolza.WPNativeBeltramiDifferential.antiLinearMap_apply
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_apply
#print Bolza.WPNativeBeltramiDifferential.antiLinearMap_linearPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_linearPart
#print Bolza.WPNativeBeltramiDifferential.antiLinearMap_antiPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_antiPart
#print Bolza.WPNativeBeltramiDifferential.antiLinearMap_determinant
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_determinant
