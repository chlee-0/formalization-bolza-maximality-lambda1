/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The sum over the group in the calibration inequality. A test function whose translates have sum one removes the boundary term, and the
inequality becomes `area F ≤ ∫ C` on a fundamental domain `F`. The area formula for an injective map then gives `‖ν‖² ≤ a 𝓔 / (a + 𝓔)`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.CalibrationSum

open MeasureTheory Complex ComplexConjugate Topology RationalCalibration CalibrationStokes
open UpperHalfPlane hiding I
open scoped ContDiff ENNReal NNReal Manifold MatrixGroups

theorem weight_mul (f : ℂ → ℝ) (z : ℍ) : ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • (z.im ^ 2 * f z) = f z := by
  have := z.im_pos.ne'
  rw [NNReal.smul_def]; push_cast; simp only [smul_eq_mul]; field_simp

theorem measurable_weight : Measurable fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) := by
  have h : Continuous fun z : ℍ => NNReal.mk z.im z.im_pos.le := continuous_im.subtype_mk _
  exact (measurable_const.div h.measurable).pow_const 2

theorem integrable_half {f : ℂ → ℝ} (h : Integrable f) : Integrable fun z : ℍ => z.im ^ 2 * f z := by
  rw [volume_def, integrable_withDensity_iff_integrable_smul measurable_weight]
  simp only [weight_mul]
  have := measurableEmbedding_coe.integrable_map_iff (μ := volume.comap UpperHalfPlane.coe) (g := f)
  rw [measurableEmbedding_coe.map_comap] at this
  exact this.1 h.integrableOn

theorem integral_half {f : ℂ → ℝ} (h : ∀ z : ℂ, z.im ≤ 0 → f z = 0) : ∫ z, f z = ∫ z : ℍ, z.im ^ 2 * f z := by
  rw [volume_def, integral_withDensity_eq_integral_smul measurable_weight]
  simp only [weight_mul]
  rw [← measurableEmbedding_coe.integral_map, measurableEmbedding_coe.map_comap]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h z ?_).symm
  by_contra hn
  exact hz ⟨⟨z, not_le.1 hn⟩, rfl⟩

theorem unfold {Γ : Type*} [Group Γ] [MulAction Γ ℍ] [Countable Γ] [MeasurableConstSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
    {F : Set ℍ} (hF : IsFundamentalDomain Γ F volume) {f : ℍ → ℝ} (hf : Integrable f) :
    ∫ z, f z = ∫ z in F, ∑' γ : Γ, f (γ • z) := by
  rw [hF.integral_eq_tsum'' f hf, integral_tsum]
  · intro γ
    exact ((measurePreserving_smul γ (volume : Measure ℍ)).integrable_comp_of_integrable hf).aestronglyMeasurable.restrict
  · rw [← hF.lintegral_eq_tsum'' fun z => ‖f z‖ₑ]
    exact hf.2.ne

/-- The group acts by matrices of `SL(2, ℝ)`. -/
def ByMatrices (Γ : Type*) [SMul Γ ℍ] : Prop := ∀ γ : Γ, ∃ g : SL(2, ℝ), ∀ z : ℍ, γ • z = g • z

theorem sl_measurePreserving (g : SL(2, ℝ)) : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)

section
variable {Γ : Type*} [Group Γ] [MulAction Γ ℍ]
theorem ByMatrices.preserving (h : ByMatrices Γ) (γ : Γ) : MeasurePreserving (fun z : ℍ => γ • z) volume volume := by
  obtain ⟨g, hg⟩ := h γ
  simpa only [hg] using sl_measurePreserving g
theorem ByMatrices.measurable (h : ByMatrices Γ) : MeasurableConstSMul Γ ℍ := ⟨fun γ => (h.preserving γ).measurable⟩
theorem ByMatrices.invariant (h : ByMatrices Γ) : SMulInvariantMeasure Γ ℍ volume :=
  ⟨fun γ _ hs => (h.preserving γ).measure_preimage hs.nullMeasurableSet⟩
theorem ByMatrices.continuous (h : ByMatrices Γ) : ContinuousConstSMul Γ ℍ := ⟨fun γ => by
  obtain ⟨g, hg⟩ := h γ
  simp only [hg]; exact continuous_const_smul g⟩
end

section

/-- The Moebius map of a matrix on the plane. -/
def mob (g : SL(2, ℝ)) (z : ℂ) : ℂ := ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))
def jac (g : SL(2, ℝ)) (z : ℂ) : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)

theorem det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by have := g.det_coe; rwa [Matrix.det_fin_two] at this
theorem jac_ne (g : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) : jac g z ≠ 0 := denom_ne (det_eq g) hz
theorem coe_smul_eq (g : SL(2, ℝ)) (z : ℍ) : ((g • z : ℍ) : ℂ) = mob g z := by rw [coe_specialLinearGroup_apply]; rfl

theorem mob_im (g : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) : (mob g z).im = z.im * ‖((jac g z) ^ 2)⁻¹‖ := by
  have h := coe_smul_eq g ⟨z, hz⟩
  have h2 : (g • (⟨z, hz⟩ : ℍ)).im = z.im / normSq (jac g z) := by
    rw [show g • (⟨z, hz⟩ : ℍ) = (g : GL (Fin 2) ℝ) • (⟨z, hz⟩ : ℍ) from rfl, UpperHalfPlane.im_smul_eq_div_normSq]
    simp [jac, denom]
  have h3 : (mob g z).im = (g • (⟨z, hz⟩ : ℍ)).im := by rw [← h]; rfl
  rw [h3, h2, normSq_eq_norm_sq, norm_inv, norm_pow, div_eq_mul_inv]

theorem mob_deriv (g : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) : HasDerivAt (mob g) ((jac g z) ^ 2)⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ => (g 0 0 : ℂ) * w + (g 0 1 : ℂ)) (g 0 0 : ℂ) z := by simpa using ((hasDerivAt_id z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (g 1 0 : ℂ) z := by simpa using ((hasDerivAt_id z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
  have hj := jac_ne g hz
  refine (h1.div h2 hj).congr_deriv ?_
  have hd : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast det_eq g
  unfold jac at hj ⊢
  field_simp
  linear_combination hd

/-- The area form of two real-linear functionals scales with `|m|²`. -/
theorem wedge_scale (P Q : ℂ →L[ℝ] ℝ) (m : ℂ) : P m * Q (m * I) - P (m * I) * Q m = ‖m‖ ^ 2 * (P 1 * Q I - P I * Q 1) := by
  have h (T : ℂ →L[ℝ] ℝ) (w : ℂ) : T w = w.re * T 1 + w.im * T I := by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h P m, h P (m * I), h Q m, h Q (m * I), ← normSq_eq_norm_sq, normSq_apply]
  simp; ring_nf

/-- The pulled-back form as a functional. -/
def omega (φ : ℂ → ℂ) (G A B : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  reCLM.comp (alpha φ (z, G z) • (A z • ContinuousLinearMap.id ℝ ℂ + B z • (conjCLE : ℂ →L[ℝ] ℂ)) + beta (z, G z) • ContinuousLinearMap.id ℝ ℂ)

theorem omega_apply (φ : ℂ → ℂ) (G A B : ℂ → ℂ) (z h : ℂ) :
    omega φ G A B z h = (alpha φ (z, G z) * (A z * h + B z * conj h) + beta (z, G z) * h).re := by
  simp [omega, -mul_re, -add_re]
  simp only [← add_re, ← mul_add]
theorem omega_one (φ : ℂ → ℂ) (G A B : ℂ → ℂ) (z : ℂ) : omega φ G A B z 1 = compX (alpha φ) beta G A B z := by
  rw [omega_apply, compX]; simp
theorem omega_I (φ : ℂ → ℂ) (G A B : ℂ → ℂ) (z : ℂ) : omega φ G A B z I = compY (alpha φ) beta G A B z := by
  rw [omega_apply, compY, conj_I]
  refine congrArg Complex.re ?_
  ring

variable {φ G A B : ℂ → ℂ} {η : ℂ → ℝ} {g : SL(2, ℝ)} {z : ℂ}

/-- The transformation of the two derivatives of an equivariant map. -/
def Trans (G A B : ℂ → ℂ) (g : SL(2, ℝ)) (z : ℂ) : Prop :=
  A (mob g z) * ((jac g z) ^ 2)⁻¹ = ((jac g (G z)) ^ 2)⁻¹ * A z ∧ B (mob g z) * conj ((jac g z) ^ 2)⁻¹ = ((jac g (G z)) ^ 2)⁻¹ * B z

theorem trans_of_deriv (hz : 0 < z.im) (hG : 0 < (G z).im) (he : ∀ᶠ w in nhds z, G (mob g w) = mob g (G w))
    (h1 : HasFDerivAt G (A z • ContinuousLinearMap.id ℝ ℂ + B z • (conjCLE : ℂ →L[ℝ] ℂ)) z)
    (h2 : HasFDerivAt G (A (mob g z) • ContinuousLinearMap.id ℝ ℂ + B (mob g z) • (conjCLE : ℂ →L[ℝ] ℂ)) (mob g z)) : Trans G A B g z := by
  have a := h2.comp z ((mob_deriv g hz).hasFDerivAt.restrictScalars ℝ)
  have b := ((mob_deriv g hG).hasFDerivAt.restrictScalars ℝ).comp z h1
  have c := HasFDerivAt.unique a (b.congr_of_eventuallyEq he)
  have c1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) c
  have c2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T I) c
  simp at c1 c2
  have hI : I * I = -1 := I_mul_I
  constructor
  · linear_combination (c1 - I * c2) / 2 + (A (mob g z) * (jac g z ^ 2)⁻¹ - B (mob g z) * (conj (jac g z) ^ 2)⁻¹ - (jac g (G z) ^ 2)⁻¹ * A z + (jac g (G z) ^ 2)⁻¹ * B z) / 2 * hI
  · simp only [map_inv₀, map_pow]
    linear_combination (c1 + I * c2) / 2 - (A (mob g z) * (jac g z ^ 2)⁻¹ - B (mob g z) * (conj (jac g z) ^ 2)⁻¹ - (jac g (G z) ^ 2)⁻¹ * A z + (jac g (G z) ^ 2)⁻¹ * B z) / 2 * hI

theorem omega_trans (hz : 0 < z.im) (hG : 0 < (G z).im) (he : G (mob g z) = mob g (G z)) (hφ : φ (mob g (G z)) = jac g (G z) ^ 4 * φ (G z))
    (ht : Trans G A B g z) (h : ℂ) : omega φ G A B (mob g z) (((jac g z) ^ 2)⁻¹ * h) = omega φ G A B z h := by
  obtain ⟨i1, i2⟩ := RationalCalibration.invariant (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1) (φ := φ) (det_eq g) hz hG hφ
  have j1 := jac_ne g hz
  have j2 := jac_ne g hG
  rw [omega_apply, omega_apply, he]
  change alpha φ (mob g z, mob g (G z)) = jac g (G z) ^ 2 * _ at i1
  change beta (mob g z, mob g (G z)) = jac g z ^ 2 * _ at i2
  rw [i1, i2, map_mul]
  refine congrArg Complex.re ?_
  have e1 : jac g (G z) ^ 2 * ((jac g (G z)) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 j2)
  have e2 : jac g z ^ 2 * ((jac g z) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 j1)
  linear_combination (jac g (G z) ^ 2 * alpha φ (z, G z) * h) * ht.1 + (jac g (G z) ^ 2 * alpha φ (z, G z) * conj h) * ht.2
    + alpha φ (z, G z) * (A z * h + B z * conj h) * e1 + beta (z, G z) * h * e2

/-- The two-form with the test function at `g z` is the two-form at `z` with the translated test function. -/
theorem boundary_trans (hz : 0 < z.im) (hG : 0 < (G z).im) (he : G (mob g z) = mob g (G z)) (hφ : φ (mob g (G z)) = jac g (G z) ^ 4 * φ (G z))
    (ht : Trans G A B g z) (hη : DifferentiableAt ℝ η (mob g z)) :
    (mob g z).im ^ 2 * (compX (alpha φ) beta G A B (mob g z) * fderiv ℝ η (mob g z) I - compY (alpha φ) beta G A B (mob g z) * fderiv ℝ η (mob g z) 1)
      = z.im ^ 2 * (compX (alpha φ) beta G A B z * fderiv ℝ (fun w => η (mob g w)) z I - compY (alpha φ) beta G A B z * fderiv ℝ (fun w => η (mob g w)) z 1) := by
  have hd (h : ℂ) : fderiv ℝ (fun w => η (mob g w)) z h = fderiv ℝ η (mob g z) (((jac g z) ^ 2)⁻¹ * h) := by
    rw [show (fun w => η (mob g w)) = η ∘ mob g from rfl, (hη.hasFDerivAt.comp z ((mob_deriv g hz).hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [mul_comm]
  simp only [← omega_one, ← omega_I]
  rw [hd, hd, ← omega_trans hz hG he hφ ht 1, ← omega_trans hz hG he hφ ht I, mul_one, mob_im g hz]
  linear_combination (-(z.im ^ 2)) * wedge_scale (omega φ G A B (mob g z)) (fderiv ℝ η (mob g z)) ((jac g z) ^ 2)⁻¹

/-- The right side of the calibration inequality is invariant. -/
def dens (φ G A B : ℂ → ℂ) (z : ℂ) : ℝ := z.im / (G z).im * ‖A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)‖

theorem dens_trans (hz : 0 < z.im) (hG : 0 < (G z).im) (he : G (mob g z) = mob g (G z)) (hφ : φ (mob g (G z)) = jac g (G z) ^ 4 * φ (G z))
    (ht : Trans G A B g z) : dens φ G A B (mob g z) = dens φ G A B z := by
  have j1 := jac_ne g hz
  have j2 := jac_ne g hG
  have n1 := norm_ne_zero_iff.2 j1
  have n2 := norm_ne_zero_iff.2 j2
  have c2 : conj (jac g (G z)) ≠ 0 := (map_ne_zero _).2 j2
  have a : A (mob g z) = ((jac g (G z)) ^ 2)⁻¹ * A z * jac g z ^ 2 := by rw [← ht.1]; field_simp
  have b : B (mob g z) = ((jac g (G z)) ^ 2)⁻¹ * B z * conj (jac g z) ^ 2 := by
    have : conj (jac g z) ≠ 0 := (map_ne_zero _).2 j1
    rw [← ht.2]; simp only [map_inv₀, map_pow]; field_simp
  have k : ((mob g (G z)).im : ℂ) = (G z).im / (jac g (G z) * conj (jac g (G z))) := by
    rw [mob_im g hG, mul_conj, normSq_eq_norm_sq]; push_cast; simp [div_eq_mul_inv]
  have key : A (mob g z) + (mob g (G z)).im ^ 2 * conj (φ (mob g (G z))) * conj (B (mob g z))
      = jac g z ^ 2 * ((jac g (G z)) ^ 2)⁻¹ * (A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)) := by
    rw [a, b, k, hφ]; simp only [map_mul, map_inv₀, map_pow, conj_conj]; field_simp
  rw [dens, he, key, mob_im g hz, mob_im g hG, dens]
  simp only [norm_mul, norm_inv, norm_pow]
  have := hG.ne'
  field_simp
end

section
theorem mob_contDiffAt (g : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ (mob g) z :=
  ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) (jac_ne g hz))

theorem exists_bump {K : Set ℍ} (hK : IsCompact K) : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ z ∈ tsupport ψ, 0 < z.im) ∧
    (∀ z, 0 ≤ ψ z) ∧ ∀ z ∈ K, ψ (z : ℂ) = 1 := by
  obtain ⟨S, hS, hKS, hSU⟩ := exists_compact_between (hK.image UpperHalfPlane.continuous_coe) (isOpen_lt continuous_const Complex.continuous_im : IsOpen {z : ℂ | 0 < z.im})
    (by rintro _ ⟨z, -, rfl⟩; exact z.im_pos)
  obtain ⟨ρ, h1, h0, h2⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ) (hK.image UpperHalfPlane.continuous_coe).isClosed hKS
  have hs : tsupport ρ ⊆ S := closure_minimal (fun w hw => by_contra fun hn => hw (h0 w hn)) hS.isClosed
  exact ⟨ρ, ρ.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact hS (subset_closure.trans hs), fun z hz => hSU (hs hz),
    fun z => (h2 z).1, fun z hz => h1.self_of_nhdsSet _ (Set.mem_image_of_mem _ hz)⟩

variable {Γ : Type*} [Group Γ] [MulAction Γ ℍ] {m : Γ → SL(2, ℝ)}

/-- Near a point of the half-plane only finitely many translates of a test function are not zero. -/
theorem locally_finite [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z) {ψ : ℂ → ℝ} (hc : HasCompactSupport ψ)
    (hs : ∀ z ∈ tsupport ψ, 0 < z.im) {z : ℂ} (hz : 0 < z.im) :
    ∃ s : Finset Γ, ∀ᶠ w in 𝓝 z, 0 < w.im ∧ ∀ γ ∉ s, ψ (mob (m γ) w) = 0 := by
  obtain ⟨N, hN, hzN⟩ := exists_compact_mem_nhds (⟨z, hz⟩ : ℍ)
  have hL : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport ψ) :=
    isOpenEmbedding_coe.isInducing.isCompact_preimage' hc fun w hw => ⟨⟨w, hs w hw⟩, rfl⟩
  have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hN hL
  refine ⟨hf.toFinset, ?_⟩
  have hn : UpperHalfPlane.coe '' N ∈ 𝓝 z := isOpenEmbedding_coe.isOpenMap.image_mem_nhds hzN
  filter_upwards [hn]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.im_pos, fun γ hγ => by_contra fun h => hγ ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨γ • w, Set.mem_image_of_mem _ hw, ?_⟩
  change ((γ • w : ℍ) : ℂ) ∈ tsupport ψ
  rw [hm, coe_smul_eq]; exact subset_tsupport _ h

/-- **A smooth function with compact support whose translates have sum one.** -/
theorem exists_unity [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z) {K : Set ℍ} (hK : IsCompact K)
    (hKc : ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K) :
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ z ∈ tsupport η, 0 < z.im) ∧ (∀ z, 0 ≤ η z) ∧
      ∀ z : ℂ, 0 < z.im → ∑' γ : Γ, η (mob (m γ) z) = 1 := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_bump hK
  let T : ℂ → ℝ := fun w => ∑' γ : Γ, ψ (mob (m γ) w)
  have co (γ : Γ) (z : ℍ) : mob (m γ) z = ((γ • z : ℍ) : ℂ) := by rw [hm, coe_smul_eq]
  have hT {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ T z ∧ 0 < T z := by
    obtain ⟨s, hs⟩ := locally_finite hm h2 h3 hz
    have e : T =ᶠ[𝓝 z] fun w => ∑ γ ∈ s, ψ (mob (m γ) w) := by
      filter_upwards [hs] with w hw using tsum_eq_sum hw.2
    refine ⟨(ContDiffAt.sum fun γ _ => (h1.contDiffAt.comp z (mob_contDiffAt (m γ) hz))).congr_of_eventuallyEq e, ?_⟩
    obtain ⟨γ, hγ⟩ := hKc ⟨z, hz⟩
    have h6 : ψ (mob (m γ) z) = 1 := by have := h5 _ hγ; rwa [← co] at this
    have h7 : γ ∈ s := by_contra fun hn => by have := hs.self_of_nhds.2 γ hn; rw [h6] at this; exact one_ne_zero this
    rw [e.eq_of_nhds]
    exact lt_of_lt_of_le (by rw [h6]; exact one_pos) (Finset.single_le_sum (f := fun γ => ψ (mob (m γ) z)) (fun γ _ => h4 _) h7)
  have hinv (δ : Γ) (z : ℍ) : T ((δ • z : ℍ) : ℂ) = T z := by
    simp only [T, co, ← mul_smul]
    exact (Equiv.mulRight δ).tsum_eq fun γ => ψ ((γ • z : ℍ) : ℂ)
  have ts : tsupport (fun w => ψ w / T w) ⊆ tsupport ψ := closure_mono fun w hw h => hw (by simp [h])
  refine ⟨fun w => ψ w / T w, ?_, h2.mono fun w hw h => hw (by simp [h]), fun z hz => h3 z (ts hz), fun z => div_nonneg (h4 z) (tsum_nonneg fun _ => h4 _), fun z hz => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport ψ
    · exact h1.contDiffAt.div (hT (h3 w hw)).1 (hT (h3 w hw)).2.ne'
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with v hv; simp [hv]
  · have e (γ : Γ) : ψ (mob (m γ) z) / T (mob (m γ) z) = ψ (mob (m γ) z) / T z := by
      rw [show mob (m γ) z = ((γ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) from co γ ⟨z, hz⟩, hinv]
    simp only [e]
    rw [tsum_div_const]; exact div_self (hT hz).2.ne'

/-- The derivatives of the translates have sum zero. -/
theorem tsum_fderiv [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z) {η : ℂ → ℝ} (h1 : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : ∀ z ∈ tsupport η, 0 < z.im) (hu : ∀ z : ℂ, 0 < z.im → ∑' γ : Γ, η (mob (m γ) z) = 1) {z : ℂ} (hz : 0 < z.im) (p q : ℝ) :
    ∑' γ : Γ, z.im ^ 2 * (p * fderiv ℝ (fun w => η (mob (m γ) w)) z I - q * fderiv ℝ (fun w => η (mob (m γ) w)) z 1) = 0 := by
  obtain ⟨s, h⟩ := locally_finite hm hc hs hz
  have z0 (γ : Γ) (hγ : γ ∉ s) : fderiv ℝ (fun w => η (mob (m γ) w)) z = 0 := by
    have : (fun w => η (mob (m γ) w)) =ᶠ[𝓝 z] fun _ => 0 := by filter_upwards [h] with w hw using hw.2 γ hγ
    rw [this.fderiv_eq]; simp
  have d (γ : Γ) : DifferentiableAt ℝ (fun w => η (mob (m γ) w)) z := (h1.contDiffAt.comp z (mob_contDiffAt (m γ) hz)).differentiableAt (by simp)
  have sum0 : ∑ γ ∈ s, fderiv ℝ (fun w => η (mob (m γ) w)) z = 0 := by
    have e : (fun w => ∑ γ ∈ s, η (mob (m γ) w)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [h] with w hw
      rw [← hu w hw.1, tsum_eq_sum hw.2]
    rw [← fderiv_fun_sum fun γ _ => d γ, e.fderiv_eq]; simp
  rw [tsum_eq_sum (s := s) fun γ hγ => by rw [z0 γ hγ]; simp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← _root_.sum_apply, ← _root_.sum_apply, sum0]
  simp
end

/-! ### The sum over the group -/

section Main
variable {φ G A B : ℂ → ℂ} {Γ : Type*} [Group Γ] [MulAction Γ ℍ] {m : Γ → SL(2, ℝ)}

/-- The real derivative with Wirtinger coefficients `a`, `b`. -/
def wirt (a b : ℂ) : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ)

theorem ae_half {P : ℂ → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ z : ℍ, P z := by
  rw [volume_def]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have : ∀ᵐ z ∂((volume.comap UpperHalfPlane.coe).map UpperHalfPlane.coe), P z := by
    rw [measurableEmbedding_coe.map_comap]; exact ae_restrict_of_ae h
  exact measurableEmbedding_coe.ae_map_iff.1 this

theorem ae_translates [Countable Γ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z) {P : ℍ → Prop} (h : ∀ᵐ z : ℍ, P z) : ∀ᵐ z : ℍ, ∀ γ : Γ, P (γ • z) :=
  ae_all_iff.2 fun γ => (ByMatrices.preserving (fun γ => ⟨m γ, hm γ⟩) γ).quasiMeasurePreserving.ae h

theorem continuous_mul_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℂ → ℝ} (h1 : Continuous η) (hs : ∀ z ∈ tsupport η, 0 < z.im) {r : ℂ → E}
    (hr : ∀ z : ℂ, 0 < z.im → ContinuousAt r z) : Continuous fun z => η z • r z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport η
  · exact h1.continuousAt.smul (hr z (hs z hz))
  · refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with v hv; simp [hv]

/-- The right side of the calibration inequality is integrable for `Sob` maps. -/
theorem integrable_dens (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z)))
    (hH : ∀ z, 0 < z.im → 0 < (G z).im) {η : ℂ → ℝ} (h1 : Continuous η) (hc : HasCompactSupport η) (hs : ∀ z ∈ tsupport η, 0 < z.im) (h0 : ∀ z, 0 ≤ η z) :
    Integrable fun z => 2 * (z.im / (G z).im) * ‖A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)‖ * (η z / z.im ^ 2) := by
  have lA : LocallyIntegrable A := by
    have := ((locInt hG.memx).sub ((locInt hG.memy).smul I)).smul (1 / 2 : ℂ)
    refine this.congr (.of_forall fun z => ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linear_combination (-(A z - B z) / 2) * I_mul_I
  have lB : LocallyIntegrable B := by
    have := ((locInt hG.memx).add ((locInt hG.memy).smul I)).smul (1 / 2 : ℂ)
    refine this.congr (.of_forall fun z => ?_)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination ((A z - B z) / 2) * I_mul_I
  let r : ℂ → ℝ := fun z => 2 * (z.im / (G z).im) / z.im ^ 2
  have cG : Continuous fun z => (G z).im := Complex.continuous_im.comp hG.cont
  have cr (z : ℂ) (hz : 0 < z.im) : ContinuousAt r z :=
    (continuousAt_const.mul (Complex.continuous_im.continuousAt.div cG.continuousAt (hH z hz).ne')).div (Complex.continuous_im.continuousAt.pow 2) (pow_ne_zero 2 hz.ne')
  have cφ (z : ℂ) (hz : 0 < z.im) : ContinuousAt (fun z => φ (G z)) z :=
    ContinuousAt.comp (hφ.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hH z hz))).continuousAt hG.cont.continuousAt
  have c1 : Continuous fun z => η z • (r z : ℂ) := continuous_mul_of_support h1 hs fun z hz => continuous_ofReal.continuousAt.comp (cr z hz)
  have c2 : Continuous fun z => η z • ((r z : ℂ) * (G z).im ^ 2 * φ (G z)) := continuous_mul_of_support h1 hs fun z hz =>
    ((continuous_ofReal.continuousAt.comp (cr z hz)).mul ((continuous_ofReal.continuousAt.comp cG.continuousAt).pow 2)).mul (cφ z hz)
  have i1 := lA.integrable_smul_left_of_hasCompactSupport c1 hc.smul_right
  have i2 := lB.integrable_smul_left_of_hasCompactSupport c2 hc.smul_right
  refine (i1.add ((conjCLE : ℂ →L[ℝ] ℂ).integrable_comp i2)).norm.congr (.of_forall fun z => ?_)
  by_cases hz : 0 < z.im
  · have hr : 0 ≤ η z * r z := mul_nonneg (h0 z) (by have := hH z hz; positivity)
    have : (η z • (r z : ℂ)) • A z + conj ((η z • ((r z : ℂ) * (G z).im ^ 2 * φ (G z))) • B z)
        = ((η z * r z : ℝ) : ℂ) * (A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)) := by
      simp only [smul_eq_mul, real_smul, map_mul, map_pow, conj_ofReal]; push_cast; ring
    simp only [Pi.add_apply]
    change ‖(η z • (r z : ℂ)) • A z + conj ((η z • ((r z : ℂ) * (G z).im ^ 2 * φ (G z))) • B z)‖ = _
    rw [this, norm_mul, norm_real, Real.norm_of_nonneg hr]; simp only [r]; ring
  · have : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hs z h)
    simp [this]

/-- **The calibration inequality on a fundamental domain.** The boundary term has sum zero over the group. -/
theorem area_le [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z)
    {F K : Set ℍ} (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) (hKc : ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K)
    (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hν : ∀ p : ℂ, 0 < p.im → p.im ^ 2 * ‖φ p‖ ≤ 1 / 3)
    (hφ4 : ∀ (γ : Γ) (p : ℂ), 0 < p.im → φ (mob (m γ) p) = jac (m γ) p ^ 4 * φ p)
    (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z))) (hH : ∀ z, 0 < z.im → 0 < (G z).im)
    (hGe : ∀ (γ : Γ) (z : ℂ), 0 < z.im → G (mob (m γ) z) = mob (m γ) (G z))
    (hD : ∀ᵐ z, 0 < z.im → HasFDerivAt G (wirt (A z) (B z)) z) (hJ : ∀ᵐ z, 0 < z.im → ‖B z‖ ≤ ‖A z‖) :
    (volume : Measure ℍ).real F ≤ ∫ z in F, dens φ G A B z := by
  have hΓ : ByMatrices Γ := fun γ => ⟨m γ, hm γ⟩
  have := hΓ.measurable
  have := hΓ.invariant
  obtain ⟨η, e1, e2, e3, e4, e5⟩ := exists_unity hm hK hKc
  have co (γ : Γ) (z : ℍ) : ((γ • z : ℍ) : ℂ) = mob (m γ) z := by rw [hm, coe_smul_eq]
  have off (z : ℂ) (hz : z.im ≤ 0) : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => (e3 z h).not_ge hz
  have dff (z : ℂ) (hz : z.im ≤ 0) : fderiv ℝ η z = 0 := fderiv_of_notMem_tsupport ℝ fun h => (e3 z h).not_ge hz
  have tr : ∀ᵐ z : ℍ, ∀ γ : Γ, Trans G A B (m γ) z := by
    have h := ae_half hD
    filter_upwards [h, ae_translates hm h] with z a b γ
    have b' := b γ (γ • z).im_pos
    rw [co] at b'
    refine trans_of_deriv z.im_pos (hH _ z.im_pos) ?_ (a z.im_pos) b'
    have hOpen : IsOpen {w : ℂ | (0 : ℝ) < w.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have hz : (z : ℂ) ∈ {w : ℂ | (0 : ℝ) < w.im} := z.im_pos
    filter_upwards [hOpen.mem_nhds hz] with w hw using hGe γ w hw
  have hi := integrable_dens hφ hG hH e1.continuous e2 e3 e4
  have main := calibration_inequality hφ hG hH e1 e2 e3 e4 hν hJ hi
  -- the area
  have q : Integrable fun z : ℂ => 2 * (η z / z.im ^ 2) := by
    have c : Continuous fun z => η z • (2 / z.im ^ 2 : ℝ) := continuous_mul_of_support e1.continuous e3 fun z hz =>
      continuousAt_const.div (Complex.continuous_im.continuousAt.pow 2) (pow_ne_zero 2 hz.ne')
    refine (c.integrable_of_hasCompactSupport e2.smul_right).congr (.of_forall fun z => ?_)
    simp only [smul_eq_mul]; ring
  have i1 : ∫ z : ℂ, 2 * (η z / z.im ^ 2) = 2 * (volume : Measure ℍ).real F := by
    rw [integral_half fun z hz => by rw [off z hz]; simp, unfold hF (integrable_half q)]
    have : ∀ z : ℍ, ∑' γ : Γ, (γ • z).im ^ 2 * (2 * (η (γ • z : ℍ) / ((γ • z : ℍ) : ℂ).im ^ 2)) = 2 := fun z => by
      have h (γ : Γ) : (γ • z).im ^ 2 * (2 * (η (γ • z : ℍ) / ((γ • z : ℍ) : ℂ).im ^ 2)) = 2 * η (mob (m γ) z) := by
        have := (γ • z).im_pos.ne'
        rw [UpperHalfPlane.coe_im, co]; field_simp
      simp only [h]; rw [tsum_mul_left, e5 z z.im_pos, mul_one]
    simp only [this]; simp [mul_comm]
  -- the right side
  have i2 : ∫ z : ℂ, 2 * (z.im / (G z).im) * ‖A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)‖ * (η z / z.im ^ 2) = 2 * ∫ z in F, dens φ G A B z := by
    rw [integral_half fun z hz => by rw [off z hz]; simp, unfold hF (integrable_half hi), ← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [tr] with z hz
    have h (γ : Γ) : (γ • z).im ^ 2 * (2 * (((γ • z : ℍ) : ℂ).im / (G (γ • z : ℍ)).im) * ‖A (γ • z : ℍ) + (G (γ • z : ℍ)).im ^ 2 * conj (φ (G (γ • z : ℍ))) * conj (B (γ • z : ℍ))‖
        * (η (γ • z : ℍ) / ((γ • z : ℍ) : ℂ).im ^ 2)) = 2 * dens φ G A B z * η (mob (m γ) z) := by
      rw [← dens_trans z.im_pos (hH _ z.im_pos) (hGe γ z z.im_pos) (hφ4 γ _ (hH _ z.im_pos)) (hz γ), ← co, dens]
      have := (γ • z).im_pos.ne'
      rw [UpperHalfPlane.coe_im]; field_simp
    simp only [h]; rw [tsum_mul_left, e5 z z.im_pos, mul_one]
  -- the boundary term
  have i3 : ∫ z : ℂ, (compX (alpha φ) beta G A B z * fderiv ℝ η z I - compY (alpha φ) beta G A B z * fderiv ℝ η z 1) = 0 := by
    by_cases hb : Integrable fun z : ℂ => compX (alpha φ) beta G A B z * fderiv ℝ η z I - compY (alpha φ) beta G A B z * fderiv ℝ η z 1
    swap
    · exact integral_undef hb
    rw [integral_half fun z hz => by rw [dff z hz]; simp, unfold hF (integrable_half hb)]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [tr] with z hz
    refine Eq.trans (tsum_congr fun γ => ?_) (tsum_fderiv hm e1 e2 e3 e5 z.im_pos (compX (alpha φ) beta G A B z) (compY (alpha φ) beta G A B z))
    have := boundary_trans z.im_pos (hH _ z.im_pos) (hGe γ z z.im_pos) (hφ4 γ _ (hH _ z.im_pos)) (hz γ) (e1.differentiable (by simp) _)
    rw [← co] at this
    exact this
  rw [i1, i2, i3, add_zero] at main
  linarith

/-- The distortion density of the manuscript. -/
def distortion (μ : ℂ → ℂ) (z : ℍ) : ℝ := ‖μ z‖ ^ 2 / (1 - ‖μ z‖ ^ 2)

/-- The area density of the target metric, pulled back by `G`. -/
def targetArea (φ G A B : ℂ → ℂ) (z : ℍ) : ℝ :=
  (z.im / (G z).im) ^ 2 * (normSq (A z) - normSq (B z)) * (1 - ‖((G z).im : ℂ) ^ 2 * conj (φ (G z))‖ ^ 2)

/-- **The lower distortion bound on a fundamental domain,** from the chain rule and the area inequality for `G`. The energy is the integral of the distortion density. -/
theorem distortion_lower [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z)
    {F K : Set ℍ} (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) (hKc : ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K)
    (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hν : ∀ p : ℂ, 0 < p.im → p.im ^ 2 * ‖φ p‖ ≤ 1 / 3)
    (hφ4 : ∀ (γ : Γ) (p : ℂ), 0 < p.im → φ (mob (m γ) p) = jac (m γ) p ^ 4 * φ p)
    (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z))) (hH : ∀ z, 0 < z.im → 0 < (G z).im)
    (hGe : ∀ (γ : Γ) (z : ℂ), 0 < z.im → G (mob (m γ) z) = mob (m γ) (G z))
    (hD : ∀ᵐ z, 0 < z.im → HasFDerivAt G (wirt (A z) (B z)) z) (hJ : ∀ᵐ z, 0 < z.im → ‖B z‖ ≤ ‖A z‖)
    (hv : 0 < (volume : Measure ℍ).real F) {μ : ℂ → ℂ} (hμ : ∀ᵐ z, 0 < z.im → ‖μ z‖ < 1)
    (chain : ∀ᵐ z, 0 < z.im → ‖B z + (G z).im ^ 2 * conj (φ (G z)) * conj (A z)‖ = ‖μ z‖ * ‖A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)‖)
    (hE : IntegrableOn (distortion μ) F) {S : ℝ} (hQ : IntegrableOn (targetArea φ G A B) F)
    (area : ∫ z in F, targetArea φ G A B z ≤ (volume : Measure ℍ).real F - S) :
    S ≤ (volume : Measure ℍ).real F * (∫ z in F, distortion μ z) / ((volume : Measure ℍ).real F + ∫ z in F, distortion μ z) ∧ S ≤ ∫ z in F, distortion μ z := by
  have main := area_le hm hF hK hKc hφ hν hφ4 hG hH hGe hD hJ
  set a := (volume : Measure ℍ).real F with ha
  have hi : IntegrableOn (fun z : ℍ => dens φ G A B z) F := by_contra fun h => by
    rw [integral_undef h] at main; linarith
  have hfin : volume F ≠ ⊤ := fun h => by simp [ha, measureReal_def, h] at hv
  have : IsFiniteMeasure (volume.restrict F) := ⟨by simpa using hfin.lt_top⟩
  set c := (∫ z in F, dens φ G A B z) / a with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hv]; linarith
  refine RationalCalibration.normSq_le (m := volume.restrict F) (K := fun z => 2 * (dens φ G A B z - c)) (C := fun z => dens φ G A B z) (Q := targetArea φ G A B) (D := distortion μ)
    hv (by simp [ha, measureReal_def]) ((hi.sub (integrable_const c)).const_mul 2) ?_ (.of_forall fun z => by linarith) ?_ hQ area hE ?_ rfl
  · rw [integral_const_mul, integral_sub hi (integrable_const c), integral_const, hc]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul, ← ha]
    field_simp; ring
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_half hμ, ae_half chain] with z h1 h2
    have := normSq_chain (norm_nonneg _) (h1 z.im_pos) (h2 z.im_pos)
    simp only [dens, targetArea, distortion, UpperHalfPlane.coe_im]
    rw [mul_pow, this]; ring
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_half hμ] with z h1
    have h3 := h1 z.im_pos
    exact div_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg (μ z)])
end Main

/-! ### The area inequality -/

section Area
variable {φ G A B : ℂ → ℂ} {Γ : Type*} [Group Γ] [MulAction Γ ℍ] {m : Γ → SL(2, ℝ)}

theorem lintegral_half (k : ℂ → ℝ≥0∞) {s : Set ℍ} (hs : MeasurableSet s) :
    ∫⁻ z : ℍ in s, k z = ∫⁻ z in UpperHalfPlane.coe '' s, ENNReal.ofReal (1 / z.im ^ 2) * k z := by
  rw [volume_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ measurable_weight.coe_nnreal_ennreal _ hs (.of_forall fun _ => ENNReal.coe_lt_top)]
  have h := (measurableEmbedding_coe.restrict_map (volume.comap UpperHalfPlane.coe) (UpperHalfPlane.coe '' s))
  rw [measurableEmbedding_coe.map_comap, Set.preimage_image_eq _ measurableEmbedding_coe.injective,
    Measure.restrict_restrict (measurableEmbedding_coe.measurableSet_image.2 hs), Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)] at h
  rw [h, measurableEmbedding_coe.lintegral_map]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; simp

/-- An invariant density on a set that meets its translates in null sets. -/
theorem lintegral_le_of_disjoint [Countable Γ] (hΓ : ByMatrices Γ) {F E : Set ℍ} (hF : IsFundamentalDomain Γ F volume) (hE : MeasurableSet E)
    (hd : ∀ γ : Γ, γ ≠ 1 → ∀ x ∈ E, γ • x ∉ E) {f : ℍ → ℝ≥0∞} (hf : ∀ (γ : Γ) z, f (γ • z) = f z) : ∫⁻ z in E, f z ≤ ∫⁻ z in F, f z := by
  have := hΓ.measurable
  have := hΓ.invariant
  have hm : ∀ γ : Γ, MeasurableSet ((fun z : ℍ => γ • z) ⁻¹' E) := fun γ => measurable_const_smul γ hE
  calc ∫⁻ z in E, f z = ∑' γ : Γ, ∫⁻ z in F ∩ (fun z : ℍ => γ • z) ⁻¹' E, f z := by
        rw [← lintegral_indicator hE, hF.lintegral_eq_tsum'']
        refine tsum_congr fun γ => ?_
        rw [Set.inter_comm, ← Measure.restrict_restrict (hm γ), ← lintegral_indicator (hm γ)]
        refine lintegral_congr fun z => ?_
        by_cases h : γ • z ∈ E
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ (fun z : ℍ => γ • z) ⁻¹' E from h), hf]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show z ∉ (fun z : ℍ => γ • z) ⁻¹' E from h)]
    _ = ∫⁻ z in ⋃ γ : Γ, F ∩ (fun z : ℍ => γ • z) ⁻¹' E, f z := by
        refine (lintegral_iUnion₀ (fun γ => hF.nullMeasurableSet.inter (hm γ).nullMeasurableSet) ?_ f).symm
        refine Pairwise.aedisjoint fun γ δ h => Set.disjoint_left.2 ?_
        rintro z ⟨-, h1⟩ ⟨-, h2⟩
        refine hd (δ * γ⁻¹) (fun e => h (mul_inv_eq_one.1 e).symm) _ h1 ?_
        simpa [mul_smul] using h2
    _ ≤ _ := lintegral_mono_set (Set.iUnion_subset fun _ => Set.inter_subset_left)

theorem det_wirt (a b : ℂ) : (wirt a b).det = normSq a - normSq b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, wirt, normSq_apply]; ring

/-- `|ν|²` at a point of the half-plane. -/
def nuSq (φ : ℂ → ℂ) (z : ℂ) : ℝ := (z.im ^ 2 * ‖φ z‖) ^ 2

theorem nuSq_mob {g : SL(2, ℝ)} {z : ℂ} (hz : 0 < z.im) (h : φ (mob g z) = jac g z ^ 4 * φ z) : nuSq φ (mob g z) = nuSq φ z := by
  have := norm_ne_zero_iff.2 (jac_ne g hz)
  rw [nuSq, h, mob_im g hz, nuSq]; simp only [norm_mul, norm_inv, norm_pow]; field_simp

theorem continuous_half {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.im → ContinuousAt f z) : Continuous fun z : ℍ => f z :=
  continuous_iff_continuousAt.2 fun z => (hf z z.im_pos).comp UpperHalfPlane.continuous_coe.continuousAt

theorem targetArea_eq (z : ℍ) : targetArea φ G A B z = (z.im / (G z).im) ^ 2 * (normSq (A z) - normSq (B z)) * (1 - nuSq φ (G z)) := by
  rw [targetArea, nuSq]; congr 3; simp

/-- A measurable part of `F` of full measure on which a property holds and whose translates are disjoint. -/
theorem exists_part [Countable Γ] (hΓ : ByMatrices Γ) {F : Set ℍ} (hF : IsFundamentalDomain Γ F volume) {P : ℍ → Prop} (hP : ∀ᵐ z : ℍ, P z) :
    ∃ E ⊆ F, MeasurableSet E ∧ E =ᵐ[volume] F ∧ (∀ z ∈ E, P z) ∧ ∀ γ : Γ, γ ≠ 1 → ∀ z ∈ E, γ • z ∉ E := by
  have := hΓ.measurable
  have := hΓ.invariant
  have h1 : ∀ᵐ z : ℍ, ∀ γ : Γ, γ ≠ 1 → ¬ (z ∈ F ∧ γ • z ∈ F) := by
    refine ae_all_iff.2 fun γ => ?_
    by_cases hγ : γ = 1
    · exact .of_forall fun z h => (h hγ).elim
    · have h := hF.aedisjoint (show (1 : Γ) ≠ γ⁻¹ from fun e => hγ (inv_eq_one.1 e.symm))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz _ h2
      exact hz ⟨⟨z, h2.1, one_smul _ _⟩, Set.mem_inv_smul_set_iff.2 h2.2⟩
  let W : Set ℍ := {z | z ∈ F ∧ P z ∧ ∀ γ : Γ, γ ≠ 1 → γ • z ∉ F}
  have hW : W =ᵐ[volume] F := by
    filter_upwards [hP, h1] with z a b
    change (z ∈ F ∧ P z ∧ ∀ γ : Γ, γ ≠ 1 → γ • z ∉ F) ↔ z ∈ F
    exact ⟨fun h => h.1, fun h => ⟨h, a, fun γ hγ hz => b γ hγ ⟨h, hz⟩⟩⟩
  obtain ⟨E, h2, h3, h4⟩ := (hF.nullMeasurableSet.congr hW.symm).exists_measurable_subset_ae_eq
  exact ⟨E, fun z hz => (h2 hz).1, h3, h4.trans hW, fun z hz => (h2 hz).2.1, fun γ hγ z hz h => (h2 hz).2.2 γ hγ (h2 h).1⟩

/-- **The area inequality for the target metric.** `G` is injective; Lusin's condition is not necessary. -/
theorem lintegral_target_le [Countable Γ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z) {F : Set ℍ} (hF : IsFundamentalDomain Γ F volume)
    (hφ4 : ∀ (γ : Γ) (p : ℂ), 0 < p.im → φ (mob (m γ) p) = jac (m γ) p ^ 4 * φ p) (hH : ∀ z, 0 < z.im → 0 < (G z).im)
    (hGi : Set.InjOn G {z | 0 < z.im}) (hGe : ∀ (γ : Γ) (z : ℂ), 0 < z.im → G (mob (m γ) z) = mob (m γ) (G z))
    (hD : ∀ᵐ z, 0 < z.im → HasFDerivAt G (wirt (A z) (B z)) z) (hJ : ∀ᵐ z, 0 < z.im → ‖B z‖ ≤ ‖A z‖) :
    ∫⁻ z in F, ENNReal.ofReal (targetArea φ G A B z) ≤ ∫⁻ z : ℍ in F, ENNReal.ofReal (1 - nuSq φ z) := by
  have hΓ : ByMatrices Γ := fun γ => ⟨m γ, hm γ⟩
  have co (γ : Γ) (z : ℍ) : ((γ • z : ℍ) : ℂ) = mob (m γ) z := by rw [hm, coe_smul_eq]
  obtain ⟨E, hEF, hE, hEe, hEP, hEd⟩ := exists_part hΓ hF ((ae_half hD).and (ae_half hJ))
  let U : Set ℂ := UpperHalfPlane.coe '' E
  have hU : MeasurableSet U := measurableEmbedding_coe.measurableSet_image.2 hE
  have hUp : ∀ z ∈ U, 0 < z.im := by rintro _ ⟨z, -, rfl⟩; exact z.im_pos
  have d : ∀ z ∈ U, HasFDerivWithinAt G (wirt (A z) (B z)) U z := by
    rintro _ ⟨z, hz, rfl⟩; exact ((hEP z hz).1 z.im_pos).hasFDerivWithinAt
  have inj : Set.InjOn G U := hGi.mono (show U ⊆ {z : ℂ | 0 < z.im} from fun z hz => hUp z hz)
  let V : Set ℍ := UpperHalfPlane.coe ⁻¹' (G '' U)
  have hV : MeasurableSet V := measurable_coe (measurable_image_of_fderivWithin hU d inj)
  have hVU : UpperHalfPlane.coe '' V = G '' U := by
    refine Set.image_preimage_eq_of_subset ?_
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨G z, hH z (hUp z hz)⟩, rfl⟩
  have hVd : ∀ γ : Γ, γ ≠ 1 → ∀ x ∈ V, γ • x ∉ V := by
    rintro γ hγ x ⟨_, ⟨z, hz, rfl⟩, h1⟩ ⟨_, ⟨w, hw, rfl⟩, h2⟩
    rw [co, ← h1, ← hGe γ z z.im_pos, ← co] at h2
    have := UpperHalfPlane.ext (hGi w.im_pos (γ • z).im_pos h2)
    exact hEd γ hγ z hz (this ▸ hw)
  calc ∫⁻ z in F, ENNReal.ofReal (targetArea φ G A B z)
      = ∫⁻ z : ℍ in E, ENNReal.ofReal (((z : ℂ).im / (G z).im) ^ 2 * (normSq (A z) - normSq (B z)) * (1 - nuSq φ (G z))) := by
        rw [setLIntegral_congr hEe.symm]; simp only [targetArea_eq, UpperHalfPlane.coe_im]
    _ = ∫⁻ z in U, ENNReal.ofReal |(wirt (A z) (B z)).det| * (ENNReal.ofReal (1 / (G z).im ^ 2) * ENNReal.ofReal (1 - nuSq φ (G z))) := by
        rw [lintegral_half (fun z => ENNReal.ofReal ((z.im / (G z).im) ^ 2 * (normSq (A z) - normSq (B z)) * (1 - nuSq φ (G z)))) hE]
        refine setLIntegral_congr_fun hU ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz0 := z.im_pos
        have hg0 := hH z z.im_pos
        have j : 0 ≤ normSq (A z) - normSq (B z) := by
          rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sub_nonneg]; exact pow_le_pow_left₀ (norm_nonneg _) ((hEP z hz).2 z.im_pos) 2
        simp only
        rw [det_wirt, abs_of_nonneg j, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul j]
        congr 1
        have : (z : ℂ).im ≠ 0 := hz0.ne'
        field_simp
    _ = ∫⁻ p in G '' U, ENNReal.ofReal (1 / p.im ^ 2) * ENNReal.ofReal (1 - nuSq φ p) :=
        (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU d inj fun p => ENNReal.ofReal (1 / p.im ^ 2) * ENNReal.ofReal (1 - nuSq φ p)).symm
    _ = ∫⁻ z : ℍ in V, ENNReal.ofReal (1 - nuSq φ z) := by rw [← hVU, lintegral_half (fun z => ENNReal.ofReal (1 - nuSq φ z)) hV]
    _ ≤ _ := lintegral_le_of_disjoint hΓ hF hV hVd fun γ z => by rw [co, nuSq_mob z.im_pos (hφ4 γ z z.im_pos)]

/-- The pointwise chain rule for `f = g ∘ G`: `g` has the coefficient `ν` at `G z` and `f` the coefficient `μ` at `z`. -/
theorem chain_of_comp {f g : ℂ → ℂ} {z a p μ ν : ℂ} (hG : HasFDerivAt G (wirt (A z) (B z)) z) (hg : HasFDerivAt g (wirt p (ν * p)) (G z)) (hp : p ≠ 0)
    (hf : HasFDerivAt f (wirt a (μ * a)) z) (h : f =ᶠ[𝓝 z] g ∘ G) : ‖B z + ν * conj (A z)‖ = ‖μ‖ * ‖A z + ν * conj (B z)‖ := by
  have c := (hf.unique ((hg.comp z hG).congr_of_eventuallyEq h))
  have c1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) c
  have c2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T I) c
  simp [wirt] at c1 c2
  have hI : I * I = -1 := I_mul_I
  have e1 : a = p * (A z + ν * conj (B z)) := by
    linear_combination (c1 - I * c2) / 2 + (a - μ * a - p * A z + p * B z + ν * p * conj (A z) - ν * p * conj (B z)) / 2 * hI
  have e2 : μ * a = p * (B z + ν * conj (A z)) := by
    linear_combination (c1 + I * c2) / 2 - (a - μ * a - p * A z + p * B z + ν * p * conj (A z) - ν * p * conj (B z)) / 2 * hI
  have : p * (B z + ν * conj (A z)) = p * (μ * (A z + ν * conj (B z))) := by rw [← e2, e1]; ring
  rw [mul_left_cancel₀ hp this, norm_mul]

theorem jacobian_of_chain {ν a b : ℂ} {k : ℝ} (hν : ‖ν‖ < 1) (hk0 : 0 ≤ k) (hk : k < 1) (h : ‖b + ν * conj a‖ = k * ‖a + ν * conj b‖) : ‖b‖ ≤ ‖a‖ := by
  have e := normSq_chain hk0 hk h
  have h1 : 0 < 1 - ‖ν‖ ^ 2 := by nlinarith [norm_nonneg ν]
  have h2 : 0 < 1 - k ^ 2 := by nlinarith
  have h3 : 0 < 1 + k ^ 2 / (1 - k ^ 2) := by positivity
  have h4 : 0 ≤ (normSq a - normSq b) * ((1 - ‖ν‖ ^ 2) * (1 + k ^ 2 / (1 - k ^ 2))) := by rw [← mul_assoc, ← e]; positivity
  have h5 := nonneg_of_mul_nonneg_left h4 (mul_pos h1 h3)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sub_nonneg] at h5
  exact le_of_sq_le_sq h5 (norm_nonneg _)

theorem coe_quasi : QuasiMeasurePreserving UpperHalfPlane.coe (volume : Measure ℍ) (volume : Measure ℂ) := by
  refine ⟨measurable_coe.aemeasurable, ?_⟩
  rw [volume_def]
  refine ((withDensity_absolutelyContinuous _ _).map measurable_coe).trans ?_
  rw [measurableEmbedding_coe.map_comap]
  exact Measure.restrict_le_self.absolutelyContinuous

theorem _root_.Bolza.PaperSkeleton.IntegratedChart.CalibrationStokes.Sob.measurable_half (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z))) :
    AEStronglyMeasurable (fun z : ℍ => A z) ∧ AEStronglyMeasurable (fun z : ℍ => B z) := by
  have mx := (locInt hG.memx).aestronglyMeasurable.comp_quasiMeasurePreserving coe_quasi
  have my := (locInt hG.memy).aestronglyMeasurable.comp_quasiMeasurePreserving coe_quasi
  constructor
  · refine ((mx.sub (my.const_mul I)).const_mul (1 / 2)).congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, Function.comp_apply]; linear_combination (-(A z - B z) / 2) * I_mul_I
  · refine ((mx.add (my.const_mul I)).const_mul (1 / 2)).congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, Function.comp_apply]; linear_combination ((A z - B z) / 2) * I_mul_I

/-- **The lower distortion bound for an equivariant map `G`.** `‖ν‖² = ∫ |ν|² dA` and `𝓔 = ∫ |μ|²/(1 - |μ|²) dA` over a fundamental domain. The premises on `G` are
its regularity, injectivity, equivariance and the chain rule. -/
theorem wp_le_energy [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z)
    {F K : Set ℍ} (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) (hKc : ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K) (hv : 0 < (volume : Measure ℍ).real F)
    (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hν : ∀ p : ℂ, 0 < p.im → p.im ^ 2 * ‖φ p‖ ≤ 1 / 3)
    (hφ4 : ∀ (γ : Γ) (p : ℂ), 0 < p.im → φ (mob (m γ) p) = jac (m γ) p ^ 4 * φ p)
    (hG : Sob G (fun z => A z + B z) (fun z => I * (A z - B z))) (hH : ∀ z, 0 < z.im → 0 < (G z).im) (hGi : Set.InjOn G {z | 0 < z.im})
    (hGe : ∀ (γ : Γ) (z : ℂ), 0 < z.im → G (mob (m γ) z) = mob (m γ) (G z))
    (hD : ∀ᵐ z, 0 < z.im → HasFDerivAt G (wirt (A z) (B z)) z) {μ : ℂ → ℂ} (hμ : ∀ᵐ z, 0 < z.im → ‖μ z‖ < 1)
    (chain : ∀ᵐ z, 0 < z.im → ‖B z + (G z).im ^ 2 * conj (φ (G z)) * conj (A z)‖ = ‖μ z‖ * ‖A z + (G z).im ^ 2 * conj (φ (G z)) * conj (B z)‖)
    (hE : IntegrableOn (distortion μ) F) :
    ∫ z : ℍ in F, nuSq φ z ≤ (volume : Measure ℍ).real F * (∫ z in F, distortion μ z) / ((volume : Measure ℍ).real F + ∫ z in F, distortion μ z)
      ∧ ∫ z : ℍ in F, nuSq φ z ≤ ∫ z in F, distortion μ z := by
  have nb (p : ℂ) (hp : 0 < p.im) : nuSq φ p ≤ 1 / 9 := by
    have := pow_le_pow_left₀ (by positivity) (hν p hp) 2; rw [nuSq]; norm_num at this ⊢; exact this
  have hJ : ∀ᵐ z, 0 < z.im → ‖B z‖ ≤ ‖A z‖ := by
    filter_upwards [hμ, chain] with z a b hz
    refine jacobian_of_chain (k := ‖μ z‖) ?_ (norm_nonneg _) (a hz) (b hz)
    have := hν _ (hH z hz)
    simp only [norm_mul, norm_pow, norm_real, RCLike.norm_conj, Real.norm_eq_abs, sq_abs]; linarith
  have hfin : volume F ≠ ⊤ := fun h => by simp [measureReal_def, h] at hv
  have : IsFiniteMeasure (volume.restrict F) := ⟨by simpa using hfin.lt_top⟩
  have cφ : Continuous fun z : ℍ => φ z := continuous_half fun z hz => (hφ.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).continuousAt
  have cν : Continuous fun z : ℍ => nuSq φ z := ((UpperHalfPlane.continuous_im.pow 2).mul cφ.norm).pow 2
  have iν : IntegrableOn (fun z : ℍ => nuSq φ z) F :=
    Integrable.of_bound cν.aestronglyMeasurable (1 / 9) (.of_forall fun z => by rw [Real.norm_of_nonneg (show 0 ≤ nuSq φ z from sq_nonneg _)]; exact nb z z.im_pos)
  have i1 : IntegrableOn (fun z : ℍ => 1 - nuSq φ z) F := (integrable_const 1).sub iν
  have p1 : ∀ z : ℍ, 0 ≤ 1 - nuSq φ z := fun z => by linarith [nb z z.im_pos]
  have key := lintegral_target_le hm hF hφ4 hH hGi hGe hD hJ
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall p1)] at key
  have cG : Continuous fun z : ℍ => G z := hG.cont.comp UpperHalfPlane.continuous_coe
  obtain ⟨mA, mB⟩ := hG.measurable_half
  have cGi : Continuous fun z : ℍ => (G z).im := Complex.continuous_im.comp cG
  have cc : Continuous fun z : ℍ => (z.im / (G z).im) ^ 2 := (UpperHalfPlane.continuous_im.div cGi fun z => (hH z z.im_pos).ne').pow 2
  have cφG : Continuous fun z : ℍ => φ (G z) := continuous_half (f := fun z => φ (G z)) fun z hz =>
    ContinuousAt.comp (hφ.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hH z hz))).continuousAt hG.cont.continuousAt
  have cn : Continuous fun z : ℍ => 1 - nuSq φ (G z) := continuous_const.sub (((cGi.pow 2).mul cφG.norm).pow 2)
  have mQ : AEStronglyMeasurable (targetArea φ G A B) (volume : Measure ℍ) := by
    refine ((cc.aestronglyMeasurable.mul ((mA.norm.pow 2).sub (mB.norm.pow 2))).mul cn.aestronglyMeasurable).congr (.of_forall fun z => ?_)
    rw [targetArea_eq, normSq_eq_norm_sq, normSq_eq_norm_sq]; rfl
  have pQ : ∀ᵐ z ∂(volume.restrict F), 0 ≤ targetArea φ G A B z := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_half hJ] with z h
    rw [targetArea_eq, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h z.im_pos) 2))) (by linarith [nb _ (hH z z.im_pos)])
  have iQ : IntegrableOn (targetArea φ G A B) F :=
    ⟨mQ.restrict, (hasFiniteIntegral_iff_ofReal pQ).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iQ pQ, ENNReal.ofReal_le_ofReal_iff (integral_nonneg p1), integral_sub (integrable_const 1) iν] at key
  refine distortion_lower hm hF hK hKc hφ hν hφ4 hG hH hGe hD hJ hv hμ chain hE iQ (key.trans (le_of_eq ?_))
  simp [measureReal_def]
/-- The premises on `G` can hold: `G` is the identity and `μ` is the harmonic field. -/
theorem wp_le_energy_id [Countable Γ] [ProperlyDiscontinuousSMul Γ ℍ] (hm : ∀ (γ : Γ) (z : ℍ), γ • z = m γ • z)
    {F K : Set ℍ} (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) (hKc : ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K) (hv : 0 < (volume : Measure ℍ).real F)
    (hφ : DifferentiableOn ℂ φ {p | 0 < p.im}) (hν : ∀ p : ℂ, 0 < p.im → p.im ^ 2 * ‖φ p‖ ≤ 1 / 3)
    (hφ4 : ∀ (γ : Γ) (p : ℂ), 0 < p.im → φ (mob (m γ) p) = jac (m γ) p ^ 4 * φ p)
    (hE : IntegrableOn (distortion fun z => (z.im : ℂ) ^ 2 * conj (φ z)) F) :
    ∫ z : ℍ in F, nuSq φ z ≤ ∫ z in F, distortion (fun z => (z.im : ℂ) ^ 2 * conj (φ z)) z := by
  refine (wp_le_energy (G := fun z => z) (A := fun _ => 1) (B := fun _ => 0) hm hF hK hKc hv hφ hν hφ4 (by simpa only [add_zero, sub_zero, mul_one] using Sob.id) (fun z hz => hz) (fun _ _ _ _ h => h)
    (fun _ _ _ => rfl) (.of_forall fun z _ => ?_) (.of_forall fun z hz => ?_) (.of_forall fun z _ => by simp only [zero_add, map_one, mul_one, map_zero, mul_zero, add_zero, norm_one]) hE).2
  · have h := hasFDerivAt_id (𝕜 := ℝ) z
    have e : wirt 1 0 = ContinuousLinearMap.id ℝ ℂ := by ext v; simp [wirt]
    rw [e]; exact h
  · have := hν z hz
    simp only [norm_mul, norm_pow, norm_real, RCLike.norm_conj, Real.norm_eq_abs, sq_abs]; linarith

end Area
end Bolza.PaperSkeleton.IntegratedChart.CalibrationSum

#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.exists_unity
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.unfold
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.tsum_fderiv
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.trans_of_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.boundary_trans
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.dens_trans
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.integrable_dens
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.area_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.distortion_lower
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.lintegral_target_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.chain_of_comp
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.wp_le_energy
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationSum.wp_le_energy_id
