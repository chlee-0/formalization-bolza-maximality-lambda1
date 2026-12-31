/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.ImageStep
import Bolza.PaperSkeleton.IntegratedChart.CalibrationSum
import Bolza.PaperSkeleton.IntegratedChart.QCComposition
import RiemannDynamics.QC.InverseQC.SliceAC
import RiemannDynamics.QC.LengthArea.LengthAreaInverse
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The plane form of the lower distortion bound for the actual map `G = f⁻¹ ∘ g`, where `f` solves the harmonic field, `g` solves `s μ`, and the two
solutions agree on the lower half-plane. This is the premise `lower` of `ImageStep.exists_field`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin

open MeasureTheory Complex ComplexConjugate Topology Set RiemannDynamics
open RationalCalibration CalibrationStokes CalibrationSum
open QCComposition (exists_isQCAnalytic_comp)
open UpperHalfPlane hiding I
open ThetaChart ThetaChart.SmallSchwarzian ThetaChart.SchwarzianCoordinate
open BoundaryAgreement (den_ne real_im)
open KYBall.KYSchwarzianMobius (mobius)
open ProjectiveDeck (exists_mobius)
open WPNativeReflectedBanach WPNativeReflectedDeckAction
open WPNativeReflectedHarmonic (Lower)
open scoped MatrixGroups

attribute [local instance] lowerTopology reflectedComplete

local notation "M" => BoundaryAgreement.real

section Regularity
variable {f g G : ℂ → ℂ} {b bf bg : BeltramiCoeff}

theorem wirt_fderiv {z : ℂ} (h : DifferentiableAt ℝ G z) : HasFDerivAt G (wirt (dz G z) (dzbar G z)) z := by
  refine h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e : fderiv ℝ G z v = v.re * fderiv ℝ G z 1 + v.im * fderiv ℝ G z I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have h2 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  have h1 : dz G z * v = dz G z * (v.re + v.im * I) := by rw [Complex.re_add_im]
  have : wirt (dz G z) (dzbar G z) v = dz G z * v + dzbar G z * conj v := by simp [wirt]
  rw [this, e, h2, h1]
  simp only [dz, dzbar]
  linear_combination (v.im * fderiv ℝ G z I) * I_mul_I

/-- The inverse of the inverse. -/
theorem inverse_inverse (hG : IsQCAnalytic G b) {b' : BeltramiCoeff} (hi : IsQCAnalytic (⇑(hG.1.1.homeomorph G).symm) b') :
    ⇑(hi.1.1.homeomorph (⇑(hG.1.1.homeomorph G).symm)).symm = G := by
  funext z
  apply (hi.1.1.homeomorph _).injective
  rw [Homeomorph.apply_symm_apply]
  exact ((hG.1.1.homeomorph G).symm_apply_apply z).symm

/-- A quasiconformal map is in the class of the calibration, with its pointwise derivative. -/
theorem sob (hG : IsQCAnalytic G b) : Sob G (fun z => dz G z + dzbar G z) (fun z => I * (dz G z - dzbar G z)) := by
  obtain ⟨b', -, hi⟩ := hG.inverse_isQCAnalytic'
  have e1 : (fun z => dz G z + dzbar G z) = fun z => fderiv ℝ G z 1 := by funext z; simp only [dz, dzbar]; ring
  have e2 : (fun z => I * (dz G z - dzbar G z)) = fun z => fderiv ℝ G z I := by
    funext z; simp only [dz, dzbar]; linear_combination -(fderiv ℝ G z I) * I_mul_I
  have w := hi.inverse_hasWeakGradient
  have m1 := hi.inverse_partial_memLpLocOn 1
  have m2 := hi.inverse_partial_memLpLocOn I
  rw [inverse_inverse hG hi] at w m1 m2
  have acl := acl_weakGradient_of_conditionNPlus hG.1.1.continuous _ _ m1 m2 w.1 w.2
  rw [e1, e2]
  exact ⟨hG.1.1.continuous, hG.ae_differentiableAt, acl.1, acl.2, m1, m2⟩

/-- A property of almost all target points holds at `G z` for almost all `z`. -/
theorem ae_comp (hG : IsQCAnalytic G b) {P : ℂ → Prop} (h : ∀ᵐ w, P w) : ∀ᵐ z, P (G z) := by
  have := hG.inverse_conditionNPlus _ (ae_iff.mp h)
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) this
  exact ⟨G z, hz, (hG.1.1.homeomorph G).symm_apply_apply z⟩

/-- **The chain rule almost everywhere** for `g = f ∘ G`. -/
theorem chain (hf : IsQCAnalytic f bf) (hg : IsQCAnalytic g bg) (hG : IsQCAnalytic G b) (h : ∀ z, f (G z) = g z) :
    ∀ᵐ z, ‖dzbar G z + bf.μ (G z) * conj (dz G z)‖ = ‖bg.μ z‖ * ‖dz G z + bf.μ (G z) * conj (dzbar G z)‖ := by
  have t : ∀ᵐ w, DifferentiableAt ℝ f w ∧ dz f w ≠ 0 ∧ dzbar f w = bf.μ w * dz f w := by
    filter_upwards [hf.ae_differentiableAt, hf.1.2, hf.2.2] with w h1 h2 h3
    refine ⟨h1, fun h0 => ?_, h3⟩
    rw [det_fderiv_eq_wirtinger, h3, h0] at h2
    simp at h2
  filter_upwards [ae_comp hG t, hG.ae_differentiableAt, hg.ae_differentiableAt, hg.2.2] with z ⟨h1, h2, h3⟩ h4 h5 h6
  have a := wirt_fderiv h1
  have c := wirt_fderiv h5
  rw [h3] at a
  rw [h6] at c
  exact chain_of_comp (wirt_fderiv h4) a h2 c (Filter.Eventually.of_forall fun w => (h w).symm)
end Regularity

section Plane
variable {f g G : ℂ → ℂ}

theorem fixed_low (hf : Function.Injective f) (hc : Continuous G) (h : ∀ z, f (G z) = g z) (e : EqOn f g Low) {z : ℂ} (hz : z.im ≤ 0) : G z = z := by
  have h1 : Low ⊆ {z | G z = z} := fun w hw => hf ((h w).trans (e hw).symm)
  have h2 := closure_minimal h1 (isClosed_eq hc continuous_id)
  rw [Low, closure_setOfPred_im_lt] at h2
  exact h2 hz

theorem upper_of_low (hi : Function.Injective G) (h : ∀ z : ℂ, z.im ≤ 0 → G z = z) {z : ℂ} (hz : 0 < z.im) : 0 < (G z).im := by
  by_contra h0
  have := hi (h _ (not_lt.mp h0))
  rw [this] at h0
  exact h0 hz

theorem mobius_eq {A B C D A' B' C' D' u v w x : ℂ} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w)
    (hu : C * u + D ≠ 0 ∧ C' * u + D' ≠ 0 ∧ mobius A B C D u = mobius A' B' C' D' u)
    (hv : C * v + D ≠ 0 ∧ C' * v + D' ≠ 0 ∧ mobius A B C D v = mobius A' B' C' D' v)
    (hw : C * w + D ≠ 0 ∧ C' * w + D' ≠ 0 ∧ mobius A B C D w = mobius A' B' C' D' w)
    (hx : C * x + D ≠ 0) (hx' : C' * x + D' ≠ 0) : mobius A B C D x = mobius A' B' C' D' x := by
  obtain ⟨u1, u2, u3⟩ := hu
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨w1, w2, w3⟩ := hw
  rw [mobius, mobius, div_eq_div_iff u1 u2] at u3
  rw [mobius, mobius, div_eq_div_iff v1 v2] at v3
  rw [mobius, mobius, div_eq_div_iff w1 w2] at w3
  rw [mobius, mobius, div_eq_div_iff hx hx']
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr h3))
  linear_combination (x - v) * (x - w) * (v - w) * u3 - (x - u) * (x - w) * (u - w) * v3 + (x - u) * (x - v) * (u - v) * w3

/-- **Equivariance.** Two normalized solutions with invariant coefficients that agree below have the same Möbius map, so `G` commutes with `M`. -/
theorem commute {bf bg : BeltramiCoeff} (hf : IsQCAnalytic f bf) (f0 : f 0 = 0) (f1 : f 1 = 1) (hg : IsQCAnalytic g bg) (g0 : g 0 = 0) (g1 : g 1 = 1)
    (h : ∀ z, f (G z) = g z) (e : EqOn f g Low) (hH : ∀ z : ℂ, 0 < z.im → 0 < (G z).im) {p q r s : ℝ} (hd : p * s - q * r = 1)
    (if' : ∀ᵐ z : ℂ, bf.μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = bf.μ z * conj ((r : ℂ) * z + s) ^ 2)
    (ig : ∀ᵐ z : ℂ, bg.μ (M p q r s z) * ((r : ℂ) * z + s) ^ 2 = bg.μ z * conj ((r : ℂ) * z + s) ^ 2) {z : ℂ} (hz : 0 < z.im) :
    G (M p q r s z) = M p q r s (G z) := by
  obtain ⟨A, B, C, D, -, kf⟩ := exists_mobius hf f0 f1 hd if'
  obtain ⟨A', B', C', D', -, kg⟩ := exists_mobius hg g0 g1 hd ig
  have low (w : ℂ) (hw : w ∈ Low) : C * f w + D ≠ 0 ∧ C' * f w + D' ≠ 0 ∧ mobius A B C D (f w) = mobius A' B' C' D' (f w) := by
    have dn : (r : ℂ) * w + s ≠ 0 := by
      intro h0
      have := congrArg conj h0
      rw [map_add, map_mul, conj_ofReal, conj_ofReal, map_zero] at this
      exact den_ne hd (z := conj w) (by simpa using hw) this
    have hM : M p q r s w ∈ Low := by
      change (M p q r s w).im < 0
      rw [real_im hd]; exact div_neg_of_neg_of_pos hw (normSq_pos.mpr dn)
    have a := kf w dn
    have c := kg w dn
    rw [← e hw, ← e hM] at c
    exact ⟨a.1, c.1, a.2.symm.trans c.2⟩
  have fi := hf.1.1.injective
  have a := kf (G z) (den_ne hd (hH z hz))
  have c := kg z (den_ne hd hz)
  rw [← h z, ← h (M p q r s z)] at c
  apply fi
  rw [c.2, a.2]
  exact (mobius_eq (u := f (-I)) (v := f (-(2 * I))) (w := f (-(3 * I))) (fi.ne fun k => by have := congrArg Complex.im k; norm_num at this)
    (fi.ne fun k => by have := congrArg Complex.im k; norm_num at this) (fi.ne fun k => by have := congrArg Complex.im k; norm_num at this)
    (low _ (by simp)) (low _ (by simp)) (low _ (by simp)) a.1 c.1).symm
end Plane

section Field
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)}

/-- The holomorphic coefficient on the upper half-plane of a weighted quadratic below: `coef Q = y² conj φ`. -/
def field (Q : BoundedContinuousFunction Lower ℂ) (p : ℂ) : ℂ := -2 * conj (recoverLinear Q (conj p))

theorem coef_eq (Q : BoundedContinuousFunction Lower ℂ) {p : ℂ} (hp : 0 < p.im) : coef Q p = (p.im : ℂ) ^ 2 * conj (field Q p) := by
  have h : (p.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have e : recoverLinear Q (conj p) = liftLinear Q (conj p) / (((conj p).im ^ 2 : ℝ) : ℂ) := rfl
  rw [coef, field, map_mul, conj_conj, e, conj_im, neg_sq]
  simp only [map_neg, map_ofNat]
  push_cast
  field_simp

theorem norm_coef (Q : BoundedContinuousFunction Lower ℂ) {p : ℂ} (hp : 0 < p.im) : p.im ^ 2 * ‖field Q p‖ = ‖coef Q p‖ := by
  rw [coef_eq Q hp, norm_mul, norm_pow, norm_real, RCLike.norm_conj, Real.norm_eq_abs, sq_abs]

theorem field_holomorphic (Q : reflectedSpace Γ) : DifferentiableOn ℂ (field Q.val) {p | 0 < p.im} := by
  have hd := ((mem_reflectedSpace Γ Q.val).mp Q.property).1
  intro p hp
  have h1 : DifferentiableAt ℂ (recoverLinear Q.val) (conj p) := hd.differentiableAt (low_open.mem_nhds (by simpa using hp))
  have h2 := DifferentiableAt.conj_conj h1
  rw [conj_conj] at h2
  exact (h2.const_mul (-2)).differentiableWithinAt

theorem field_weight (Q : reflectedSpace Γ) (g : Γ) {p q r s : ℝ} (h : p * s - q * r = 1)
    (hγ : ∀ z : ℍ, (((g : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M p q r s z) {z : ℂ} (hz : 0 < z.im) :
    field Q.val (M p q r s z) = ((r : ℂ) * z + s) ^ 4 * field Q.val z := by
  have dn := den_ne h hz
  have hu : conj ((r : ℂ) * z + s) ≠ 0 := (map_ne_zero _).mpr dn
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  have him := real_im h z
  have hM : 0 < (M p q r s z).im := by rw [him]; exact div_pos hz (normSq_pos.mpr dn)
  have key := coef_invariant Q g h hγ z
  rw [coef_eq _ hz, coef_eq _ hM, him, ofReal_div, normSq_eq_conj_mul_self] at key
  apply (starRingEnd ℂ).injective
  rw [map_mul, map_pow]
  generalize conj (field Q.val (M p q r s z)) = X at key ⊢
  generalize conj (field Q.val z) = Y at key ⊢
  generalize conj ((r : ℂ) * z + s) = v at key hu ⊢
  generalize (r : ℂ) * z + s = u at key dn ⊢
  field_simp at key
  linear_combination key
end Field

/-- **The plane form of the lower distortion bound.** `v` is a harmonic field with norm at most `.30`, `f` its normalized solution, and `g` the
normalized solution of `s μ`. If they agree below, then `‖v‖²` is at most `s²` times the distortion integral of `μ` over the domain `F`. -/
def DistortionLower {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {V : Type} [NormedAddCommGroup V] (J : V → reflectedSpace Γ) (F : Set ℍ) (μ : ℂ → ℂ) : Prop :=
  ∀ v : V, ‖v‖ ≤ 0.30 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ f g : ℂ → ℂ, Solves (J v).val f → Normal (fun z => s * μ z) g → EqOn f g Low →
    ‖v‖ ^ 2 ≤ s ^ 2 * ∫ z in F, distortion μ z

section Scale
theorem scale_le {x k s : ℝ} (hx : 0 ≤ x) (hxk : x ≤ k) (hk : k < 1) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    0 ≤ (s * x) ^ 2 / (1 - (s * x) ^ 2) ∧ (s * x) ^ 2 / (1 - (s * x) ^ 2) ≤ s ^ 2 * (x ^ 2 / (1 - x ^ 2)) ∧ x ^ 2 / (1 - x ^ 2) ≤ k ^ 2 / (1 - k ^ 2) := by
  have h1 : (s * x) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hx hs) 2
  have h2 : x ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hx hxk 2
  have h3 : k ^ 2 < 1 := by nlinarith
  have h4 : 0 < 1 - x ^ 2 := by linarith
  refine ⟨div_nonneg (sq_nonneg _) (by linarith), ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) h4 (by linarith)
  · exact div_le_div₀ (sq_nonneg _) h2 (by linarith) (by linarith)

variable {F : Set ℍ} {μ : ℂ → ℂ} {k : ℝ}

theorem distortion_measurable (hμ : Measurable μ) : Measurable (distortion μ) := by
  have h : Measurable fun z : ℍ => ‖μ z‖ ^ 2 := ((hμ.comp measurable_coe).norm).pow_const 2
  exact h.div (measurable_const.sub h)

theorem distortion_scaled (hF : volume F ≠ ⊤) (hμ : Measurable μ) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (distortion fun z => s * μ z) F ∧ ∫ z in F, distortion (fun z => s * μ z) z ≤ s ^ 2 * ∫ z in F, distortion μ z := by
  have : IsFiniteMeasure (volume.restrict F) := ⟨by simpa using hF.lt_top⟩
  have hn : ∀ᵐ z ∂(volume.restrict F), ‖μ (z : ℍ)‖ ≤ k := ae_restrict_of_ae (ae_half hb)
  have e (z : ℍ) : distortion (fun z => s * μ z) z = (s * ‖μ z‖) ^ 2 / (1 - (s * ‖μ z‖) ^ 2) := by
    rw [distortion, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have i0 : IntegrableOn (distortion μ) F := by
    refine Integrable.of_bound (distortion_measurable hμ).aestronglyMeasurable (k ^ 2 / (1 - k ^ 2)) ?_
    filter_upwards [hn] with z h
    have a := scale_le (norm_nonneg _) h hk zero_le_one le_rfl
    rw [one_mul] at a
    rw [Real.norm_of_nonneg (show 0 ≤ distortion μ z from a.1)]; exact a.2.2
  have i1 : IntegrableOn (distortion fun z => s * μ z) F := by
    refine Integrable.mono' (i0.const_mul (s ^ 2)) (distortion_measurable (hμ.const_mul _)).aestronglyMeasurable ?_
    filter_upwards [hn] with z h
    have a := scale_le (norm_nonneg _) h hk hs.1 hs.2
    rw [e, Real.norm_of_nonneg a.1]; exact a.2.1
  refine ⟨i1, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae i1 (i0.const_mul _) ?_
  filter_upwards [hn] with z h
  rw [e]; exact (scale_le (norm_nonneg _) h hk hs.1 hs.2).2.1
end Scale

section Lower
variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} [MulAction Γ ℍ]

/-- The deck group as a properly discontinuous group of oriented isometries with a fundamental domain `F` of finite area and a compact set that
meets each orbit. On main: `Reference.BolzaWitness.included`, `NativeFundamentalDomain.bolza`, `Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul`. -/
structure Domain (Γ : Subgroup (ℍ ≃ᵢ ℍ)) [MulAction Γ ℍ] (F : Set ℍ) : Prop where
  act : ∀ (γ : Γ) (z : ℍ), γ • z = (γ : ℍ ≃ᵢ ℍ) z
  oriented : ∀ γ : Γ, ∃ a : SL(2, ℝ), ThinPartUniformizingAction.nativeSL2 a = (γ : ℍ ≃ᵢ ℍ)
  countable : Countable Γ
  proper : ProperlyDiscontinuousSMul Γ ℍ
  fundamental : IsFundamentalDomain Γ F volume
  compact : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ γ : Γ, γ • z ∈ K
  area : 0 < (volume : Measure ℍ).real F

/-- **The lower distortion bound in plane form is a theorem.** The premise `norm` is the definition of the WP norm of the field `J v`. -/
theorem distortionLower {F : Set ℍ} (D : Domain Γ F) {V : Type} [NormedAddCommGroup V] (J : V → reflectedSpace Γ) {a : ℝ} (ha : a ^ 2 ≤ 0.298793)
    (hJ : ∀ v, 2 * ‖J v‖ ≤ a * ‖v‖) (norm : ∀ v, ‖v‖ ^ 2 = ∫ z : ℍ in F, ‖coef (J v).val z‖ ^ 2)
    {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k) (hinv : Invariant Γ μ) : DistortionLower J F μ := by
  intro v hv s hs f g hf hg e
  obtain ⟨act, ori, cou, pro, fund, ⟨K, hK, hKc⟩, area⟩ := D
  choose m hm using ori
  have hmr (γ : Γ) (z : ℍ) : (((γ : ℍ ≃ᵢ ℍ) z : ℍ) : ℂ) = M (m γ 0 0) (m γ 0 1) (m γ 1 0) (m γ 1 1) z := by
    rw [← hm, ThinPartUniformizingAction.nativeSL2_apply, coe_specialLinearGroup_apply]; rfl
  have hdet (γ : Γ) := det_eq (m γ)
  have hma (γ : Γ) (z : ℍ) : γ • z = m γ • z := by rw [act, ← hm]; rfl
  -- the two solutions, with the coefficients at each point
  obtain ⟨bf, hbf, qf, f0, f1⟩ := hf
  obtain ⟨b', hb', qg, g0, g1⟩ := hg
  have hsk : ∀ᵐ z : ℂ, ‖(s : ℂ) * μ z‖ ≤ k := by
    filter_upwards [hb] with z h
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h
  let bg : BeltramiCoeff := ⟨fun z => s * μ z, hμ.const_mul _, (eLpNormEssSup_le_of_ae_bound hsk).trans_lt (ENNReal.ofReal_lt_one.mpr hk)⟩
  replace qg : IsQCAnalytic g bg := QCAffineTransport.IsQCAnalytic.congr_coeff qg hb'
  -- the map `G = f⁻¹ ∘ g`
  obtain ⟨bi, -, qi⟩ := qf.inverse_isQCAnalytic'
  let G : ℂ → ℂ := ⇑(qf.1.1.homeomorph f).symm ∘ g
  obtain ⟨bG, -, qG⟩ : ∃ b : BeltramiCoeff, _ ∧ IsQCAnalytic G b := exists_isQCAnalytic_comp qi qg
  have hG (z : ℂ) : f (G z) = g z := (qf.1.1.homeomorph f).apply_symm_apply (g z)
  have Gi := qG.1.1.injective
  have hH (z : ℂ) (hz : 0 < z.im) : 0 < (G z).im :=
    upper_of_low Gi (fun z hz => fixed_low qf.1.1.injective qG.1.1.continuous hG e hz) hz
  have small : 2 * ‖J v‖ ≤ 0.164 := (hJ v).trans (scalar ha (norm_nonneg v) hv)
  have ig (γ : Γ) : ∀ᵐ z : ℂ, bg.μ (M (m γ 0 0) (m γ 0 1) (m γ 1 0) (m γ 1 1) z) * ((m γ 1 0 : ℂ) * z + m γ 1 1) ^ 2
      = bg.μ z * conj ((m γ 1 0 : ℂ) * z + m γ 1 1) ^ 2 := by
    filter_upwards [hinv γ _ _ _ _ (hdet γ) (hmr γ)] with z h
    change (s : ℂ) * μ _ * _ = s * μ z * _
    linear_combination (s : ℂ) * h
  have key := wp_le_energy (φ := field (J v).val) (G := G) (A := dz G) (B := dzbar G) (μ := fun z => s * μ z) hma fund hK hKc area
    (field_holomorphic (J v)) (fun p hp => by rw [norm_coef _ hp]; exact ((coef_le _ p).trans small).trans (by norm_num))
    (fun γ p hp => field_weight (J v) γ (hdet γ) (hmr γ) hp) (sob qG) hH Gi.injOn
    (fun γ z hz => commute qf f0 f1 qg g0 g1 hG e hH (hdet γ) (.of_forall fun z => by rw [hbf, hbf]; exact coef_invariant (J v) γ (hdet γ) (hmr γ) z) (ig γ) hz)
    (by filter_upwards [qG.ae_differentiableAt] with z h _ using wirt_fderiv h)
    (by filter_upwards [hsk] with z h _ using h.trans_lt hk)
    (by
      filter_upwards [chain qf qg qG hG] with z h hz
      rw [hbf, coef_eq _ (hH z hz)] at h
      exact h)
    (distortion_scaled (fun h => by simp [measureReal_def, h] at area) hμ hk hb hs).1
  refine (norm v).trans_le (le_trans (le_of_eq ?_) (key.2.trans (distortion_scaled (fun h => by simp [measureReal_def, h] at area) hμ hk hb hs).2))
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ‖coef (J v).val z‖ ^ 2 = nuSq _ z
  rw [nuSq, norm_coef _ z.im_pos]
end Lower

/-- **The image step without the premise `lower`.** `V` is the space of harmonic fields with the WP norm, of dimension three, `J` its inclusion.
`μ` is an invariant coefficient with distortion integral below `.09`. Its normalized solution is, below, that of a harmonic field with norm below `.30`. -/
theorem exists_field (B : Reference.BolzaWitness) [MulAction B.geometry.group ℍ] {F : Set ℍ} (D : Domain B.geometry.group F)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (hV : Module.finrank ℂ V = 3)
    (J : V ≃L[ℂ] reflectedSpace B.geometry.group) {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ v, 2 * ‖J v‖ ≤ a * ‖v‖)
    (norm : ∀ v, ‖v‖ ^ 2 = ∫ z : ℍ in F, ‖coef (J v).val z‖ ^ 2)
    {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk0 : 0 < k) (hk : k < 1) (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k)
    (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (hinv : Invariant B.geometry.group μ) (hE : ∫ z in F, distortion μ z < 0.09) :
    ∃ v : V, ‖v‖ < 0.30 ∧ ‖v‖ ^ 2 ≤ ∫ z in F, distortion μ z ∧ ∀ f g : ℂ → ℂ, Solves (J v).val f → Normal μ g → EqOn f g Low :=
  ImageStep.exists_field B hV J ha hJ hμ hk0 hk hb h0 hinv hE (distortionLower D J ha hJ norm hμ hk hb hinv)

section Cell
/-- `Domain` from the statements on main: `ThinPartAmbientCharts.action`, `BolzaWitness.included`, `NativeFundamentalDomain.bolza_countable` and
`bolza`, `Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul`, `ThinPartNativeDirichlet.translates_cover`, `NativeSurfaceCellArea.cell_area`. -/
theorem domain_of_cell {Γ : Subgroup (ℍ ≃ᵢ ℍ)} [MulAction Γ ℍ] {F : Set ℍ} (act : ∀ (γ : Γ) (z : ℍ), γ • z = (γ : ℍ ≃ᵢ ℍ) z)
    (ori : ∀ γ : Γ, ∃ a : SL(2, ℝ), ThinPartUniformizingAction.nativeSL2 a = (γ : ℍ ≃ᵢ ℍ)) (cou : Countable Γ) (pro : ProperlyDiscontinuousSMul Γ ℍ)
    (fund : IsFundamentalDomain Γ F volume) {x : ℍ} (bound : ∃ R > 0, ∀ w ∈ F, dist x w ≤ R)
    (cover : ∀ z : ℍ, ∃ (g : Γ) (q : ℍ), q ∈ F ∧ (g : ℍ ≃ᵢ ℍ) q = z) (area : (volume : Measure ℍ).real F = 4 * Real.pi) : Domain Γ F := by
  obtain ⟨R, -, hR⟩ := bound
  refine ⟨act, ori, cou, pro, fund, ⟨Metric.closedBall x R, isCompact_closedBall x R, fun z => ?_⟩, by rw [area]; positivity⟩
  obtain ⟨g, q, hq, e⟩ := cover z
  refine ⟨g⁻¹, ?_⟩
  rw [← e, ← act, inv_smul_smul, Metric.mem_closedBall, dist_comm]
  exact hR q hq

/-- The integral formula of the norm on the cell. On main: `NativeSurfaceCellArea.cell_measurePreserving`, `WPNativeBeltramiField.native_square_integrable`,
`WPNativeBolzaEvaluation.native_norm`, `QCNativeCoefficient.coverCoefficient_norm`. -/
theorem norm_of_cell {X : Type*} [MeasurableSpace X] {π : ℍ → X} {vol : Measure X} {F : Set ℍ} (hπ : MeasurePreserving π (volume.restrict F) vol)
    {n : X → ℝ} (hn : Integrable (fun p => n p ^ 2) vol) {N : ℝ} (hN : N = Real.sqrt (∫ p, n p ^ 2 ∂vol)) {c : ℍ → ℂ}
    (hc : ∀ z, ‖c z‖ = n (π z)) : N ^ 2 = ∫ z in F, ‖c z‖ ^ 2 := by
  rw [hN, Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _), ← hπ.map_eq,
    integral_map hπ.measurable.aemeasurable (hπ.map_eq.symm ▸ hn.aestronglyMeasurable)]
  exact integral_congr_ae (.of_forall fun z => congrArg (· ^ 2) (hc z).symm)

/-- **The image step from statements on main only.** `pr` is the projection to the surface with its area `vol`, `n v` the pointwise norm of `v`. -/
theorem exists_field_of_cell (B : Reference.BolzaWitness) [MulAction B.geometry.group ℍ] {F : Set ℍ} (act : ∀ (γ : B.geometry.group) (z : ℍ), γ • z = (γ : ℍ ≃ᵢ ℍ) z)
    (cou : Countable B.geometry.group) (pro : ProperlyDiscontinuousSMul B.geometry.group ℍ) (fund : IsFundamentalDomain B.geometry.group F volume)
    {x : ℍ} (bound : ∃ R > 0, ∀ w ∈ F, dist x w ≤ R) (cover : ∀ z : ℍ, ∃ (g : B.geometry.group) (q : ℍ), q ∈ F ∧ (g : ℍ ≃ᵢ ℍ) q = z)
    (area : (volume : Measure ℍ).real F = 4 * Real.pi) {X : Type*} [MeasurableSpace X] {pr : ℍ → X} {vol : Measure X}
    (hpr : MeasurePreserving pr (volume.restrict F) vol) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (hV : Module.finrank ℂ V = 3)
    {n : V → X → ℝ} (hn : ∀ v, Integrable (fun p => n v p ^ 2) vol) (hN : ∀ v, ‖v‖ = Real.sqrt (∫ p, n v p ^ 2 ∂vol))
    (J : V ≃L[ℂ] reflectedSpace B.geometry.group) (hc : ∀ (v : V) (z : ℍ), ‖-2 * (J v).val (mirrorLower z)‖ = n v (pr z))
    {a : ℝ} (ha : a ^ 2 ≤ 0.298793) (hJ : ∀ v, 2 * ‖J v‖ ≤ a * ‖v‖) {μ : ℂ → ℂ} {k : ℝ} (hμ : Measurable μ) (hk0 : 0 < k) (hk : k < 1)
    (hb : ∀ᵐ z : ℂ, ‖μ z‖ ≤ k) (h0 : ∀ᵐ z : ℂ, z.im ≤ 0 → μ z = 0) (hinv : Invariant B.geometry.group μ) (hE : ∫ z in F, distortion μ z < 0.09) :
    ∃ v : V, ‖v‖ < 0.30 ∧ ‖v‖ ^ 2 ≤ ∫ z in F, distortion μ z ∧ ∀ f g : ℂ → ℂ, Solves (J v).val f → Normal μ g → EqOn f g Low :=
  exists_field B (domain_of_cell act (Reference.surface B).orientation cou pro fund bound cover area) hV J ha hJ
    (fun v => norm_of_cell hpr (hn v) (hN v) fun z => by rw [coef_upper]; exact hc v z) hμ hk0 hk hb h0 hinv hE
end Cell

end Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin

#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.sob
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.ae_comp
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.chain
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.mobius_eq
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.commute
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.field_weight
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.distortion_scaled
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.distortionLower
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.exists_field
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.domain_of_cell
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.norm_of_cell
#print axioms Bolza.PaperSkeleton.IntegratedChart.CalibrationJoin.exists_field_of_cell
