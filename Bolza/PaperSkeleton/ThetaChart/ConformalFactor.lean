/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import RiemannDynamics.QC.MRMT.Uniqueness
import RiemannDynamics.QC.Calculus.WeylLocalGradient
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A locally Lipschitz map `P` on an open set `Ω` that satisfies the Beltrami equation of a plane
solution `f` almost everywhere is `h ∘ f` with `h` holomorphic on `f(Ω)`. `P` is not a map of the
plane and has no Sobolev premise. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.ConformalFactor

open Complex Filter MeasureTheory Set Topology RiemannDynamics
open scoped ENNReal NNReal

/-! ### Lines -/

private theorem ac_comp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {E : X → Y} {C : ℝ≥0} (hE : LipschitzWith C E) {s : ℝ → X} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval s a b) : AbsolutelyContinuousOnInterval (fun t => E (s t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun I hI hl => ?_⟩
  have key := hd I hI hl
  have hC : (0 : ℝ) ≤ C := C.coe_nonneg
  calc ∑ i ∈ Finset.range I.1, dist (E (s (I.2 i).1)) (E (s (I.2 i).2))
      ≤ ∑ i ∈ Finset.range I.1, (C : ℝ) * dist (s (I.2 i).1) (s (I.2 i).2) := Finset.sum_le_sum fun i _ => hE.dist_le_mul _ _
    _ = C * ∑ i ∈ Finset.range I.1, dist (s (I.2 i).1) (s (I.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ (C + 1) * ∑ i ∈ Finset.range I.1, dist (s (I.2 i).1) (s (I.2 i).2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at key

private theorem ae_vertical {p : ℂ → Prop} (h : ∀ᵐ w, p w) : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, p ⟨x, y⟩ := by
  have h' := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h'
  exact Measure.ae_ae_of_ae_prod h'

private theorem ae_horizontal {p : ℂ → Prop} (h : ∀ᵐ w, p w) : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, p ⟨x, y⟩ := by
  have h' := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h'
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h')

private theorem hasDerivAt_horizontal {F : ℂ → ℂ} {x y : ℝ} (h : DifferentiableAt ℝ F ⟨x, y⟩) :
    HasDerivAt (fun t : ℝ => F ⟨t, y⟩) (fderiv ℝ F ⟨x, y⟩ 1) x := by
  have e : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + y * I := by funext t; apply Complex.ext <;> simp
  have hl : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by rw [e]; exact (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
  exact h.hasFDerivAt.comp_hasDerivAt x hl

private theorem hasDerivAt_vertical {F : ℂ → ℂ} {x y : ℝ} (h : DifferentiableAt ℝ F ⟨x, y⟩) :
    HasDerivAt (fun t : ℝ => F ⟨x, t⟩) (fderiv ℝ F ⟨x, y⟩ I) y := by
  have e : (fun t : ℝ => (⟨x, t⟩ : ℂ)) = fun t : ℝ => (x : ℂ) + t * I := by funext t; apply Complex.ext <;> simp
  have hl : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I y := by
    rw [e]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact h.hasFDerivAt.comp_hasDerivAt y hl

/-! ### A Lipschitz map after the inverse of a quasiconformal map -/

private theorem locallyIntegrable_of_memLpLocOn {h : ℂ → ℂ} (hh : MemLpLocOn h 2 univ) : LocallyIntegrable h := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact memLp_one_iff_integrable.mp ((hh K (subset_univ _) hK).mono_exponent (by norm_num))

variable {b : BeltramiCoeff} {f : ℂ → ℂ}

/-- A property of almost all points `z` holds at `f⁻¹(w)` for almost all `w`. -/
theorem ae_inverse (hf : IsQCAnalytic f b) {p : ℂ → Prop} (h : ∀ᵐ z, p z) : ∀ᵐ w, p ((hf.1.1.homeomorph f).symm w) := by
  obtain ⟨q, gx, gy, hq, hg, hgx, hgy⟩ := hf.exists_weakGradient_memLpLocOn_gt_two
  refine ae_iff.mpr (measure_mono_null ?_ (lusinN_image_null_of_weakGradient hq hf.1.1.continuous hg hgx hgy (ae_iff.mp h)))
  intro w hw
  exact ⟨_, hw, (hf.1.1.homeomorph f).apply_symm_apply w⟩

theorem weakGradient_comp_inverse (hf : IsQCAnalytic f b) {E : ℂ → ℂ} {C : ℝ≥0} (hE : LipschitzWith C E) :
    let F := E ∘ (hf.1.1.homeomorph f).symm
    LocallyIntegrable (fun w => fderiv ℝ F w 1) ∧ LocallyIntegrable (fun w => fderiv ℝ F w I) ∧
      HasWeakGradient (fun w => fderiv ℝ F w 1) (fun w => fderiv ℝ F w I) F univ := by
  intro F
  set g : ℂ → ℂ := ⇑(hf.1.1.homeomorph f).symm with hg
  have gc : Continuous g := (hf.1.1.homeomorph f).continuous_symm
  have gd : ∀ᵐ w, DifferentiableAt ℝ g w := hf.inverse_differentiableAt_ae
  have L2 := hf.inverse_partial_memLpLocOn
  obtain ⟨wx, wy⟩ := hf.inverse_hasWeakGradient
  obtain ⟨ax, ay⟩ := acl_weakGradient_of_conditionNPlus gc _ _ (L2 1) (L2 I) wx wy
  have Ed : ∀ᵐ w, DifferentiableAt ℝ E (g w) := ae_inverse hf hE.ae_differentiableAt
  have Fd : ∀ᵐ w, DifferentiableAt ℝ F w := by filter_upwards [gd, Ed] with w h1 h2 using h2.comp w h1
  have hb : ∀ v, ∀ᵐ w, ‖fderiv ℝ F w v‖ ≤ ‖((C : ℝ) • fun w => fderiv ℝ g w v) w‖ := by
    intro v
    filter_upwards [gd, Ed] with w h1 h2
    have e : fderiv ℝ F w v = fderiv ℝ E (g w) (fderiv ℝ g w v) := by rw [fderiv_comp w h2 h1]; rfl
    rw [e, Pi.smul_apply, norm_smul, Real.norm_of_nonneg C.coe_nonneg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hE) (norm_nonneg _))
  have li : ∀ v, LocallyIntegrable fun w => fderiv ℝ F w v := fun v =>
    ((locallyIntegrable_of_memLpLocOn (L2 v)).smul (C : ℝ)).mono (measurable_fderiv_apply_const ℝ F v).aestronglyMeasurable (hb v)
  refine ⟨li 1, li I, hasWeakGradient_of_acl (hE.continuous.comp gc).locallyIntegrable (li 1) (li I) ?_ ?_⟩
  · filter_upwards [ax, ae_horizontal Fd] with y hy hd
    refine ⟨fun a b => ac_comp hE (hy.1 a b), ?_⟩
    filter_upwards [hd] with x hx using hasDerivAt_horizontal hx
  · filter_upwards [ay, ae_vertical Fd] with x hx hd
    refine ⟨fun a b => ac_comp hE (hx.1 a b), ?_⟩
    filter_upwards [hd] with y hy using hasDerivAt_vertical hy

/-! ### The conformal factor -/

private theorem wirtinger (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    T v = (1 / 2 : ℂ) * (T 1 - I * T I) * v + (1 / 2 : ℂ) * (T 1 + I * T I) * (starRingEnd ℂ) v := by
  have hv : T v = (v.re : ℂ) * T 1 + (v.im : ℂ) * T I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by rw [real_smul, real_smul, mul_one, re_add_im]]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have hc : (starRingEnd ℂ) v = (v.re : ℂ) - (v.im : ℂ) * I := by
    conv_lhs => rw [← re_add_im v]
    simp only [map_add, map_mul, conj_I, conj_ofReal]
    ring
  rw [hv, hc]
  linear_combination (-(1 / 2 : ℂ) * (T 1 - I * T I)) * (re_add_im v).symm + ((v.im : ℂ) * T I) * I_sq

/-- If two real-linear maps have the same Beltrami ratio and the first is invertible with a nonzero complex-linear part, the quotient is complex-linear. -/
private theorem quotient_complex {A T S : ℂ →L[ℝ] ℂ} {μ : ℂ} (hA : A 1 - I * A I ≠ 0) (eA : A 1 + I * A I = μ * (A 1 - I * A I))
    (eT : T 1 + I * T I = μ * (T 1 - I * T I)) (hS : ∀ v, A (S v) = v) : T (S 1) + I * T (S I) = 0 := by
  have h1 := wirtinger A (S 1)
  have hI := wirtinger A (S I)
  rw [hS] at h1 hI
  have k : (A 1 - I * A I) * (S 1 + μ * (starRingEnd ℂ) (S 1) + I * (S I + μ * (starRingEnd ℂ) (S I))) = 0 := by
    linear_combination -2 * h1 - 2 * I * hI + 2 * I_sq - ((starRingEnd ℂ) (S 1) + I * (starRingEnd ℂ) (S I)) * eA
  have k' := (mul_eq_zero.mp k).resolve_left hA
  rw [wirtinger T (S 1), wirtinger T (S I)]
  linear_combination ((T 1 - I * T I) / 2) * k' + (((starRingEnd ℂ) (S 1) + I * (starRingEnd ℂ) (S I)) / 2) * eT

private theorem dzbar_comp_inverse (hf : IsQCAnalytic f b) {P : ℂ → ℂ} {w : ℂ}
    (hd : DifferentiableAt ℝ f ((hf.1.1.homeomorph f).symm w)) (hdet : 0 < (fderiv ℝ f ((hf.1.1.homeomorph f).symm w)).det)
    (hB : dzbar f ((hf.1.1.homeomorph f).symm w) = b.μ ((hf.1.1.homeomorph f).symm w) * dz f ((hf.1.1.homeomorph f).symm w))
    (hP : DifferentiableAt ℝ P ((hf.1.1.homeomorph f).symm w))
    (hBP : dzbar P ((hf.1.1.homeomorph f).symm w) = b.μ ((hf.1.1.homeomorph f).symm w) * dz P ((hf.1.1.homeomorph f).symm w)) :
    fderiv ℝ (P ∘ (hf.1.1.homeomorph f).symm) w 1 + I * fderiv ℝ (P ∘ (hf.1.1.homeomorph f).symm) w I = 0 := by
  set g : ℂ → ℂ := ⇑(hf.1.1.homeomorph f).symm with hg
  have hfg : ∀ y, f (g y) = y := (hf.1.1.homeomorph f).apply_symm_apply
  let e : ℂ ≃L[ℝ] ℂ := (fderiv ℝ f (g w)).toContinuousLinearEquivOfDetNeZero hdet.ne'
  have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f (g w) := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  have hgd : HasFDerivAt g (e.symm : ℂ →L[ℝ] ℂ) w :=
    HasFDerivAt.of_local_left_inverse (hf.1.1.homeomorph f).continuous_symm.continuousAt (by rw [he]; exact hd.hasFDerivAt) (Eventually.of_forall hfg)
  have hF : fderiv ℝ (P ∘ g) w = (fderiv ℝ P (g w)).comp (e.symm : ℂ →L[ℝ] ℂ) := (hP.hasFDerivAt.comp w hgd).fderiv
  rw [hF]
  simp only [dz, dzbar] at hB hBP
  refine quotient_complex (A := fderiv ℝ f (g w)) (μ := b.μ (g w)) ?_ (by linear_combination 2 * hB) (by linear_combination 2 * hBP) fun v => ?_
  · intro h0
    have := det_fderiv_eq_wirtinger f (g w)
    rw [dz, h0, mul_zero, norm_zero] at this
    nlinarith [sq_nonneg ‖dzbar f (g w)‖]
  · rw [← he]; exact e.apply_symm_apply v

/-- **The conformal factor.** `P` is locally Lipschitz on `Ω` and has the Beltrami coefficient of `f` at almost all points of `Ω`.
Then `P ∘ f⁻¹` is holomorphic on `f(Ω)`. -/
theorem differentiableOn_comp_inverse (hf : IsQCAnalytic f b) {P : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hP : ∀ z ∈ Ω, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 z, LipschitzOnWith C P s) (hB : ∀ᵐ z, z ∈ Ω → dzbar P z = b.μ z * dz P z) :
    DifferentiableOn ℂ (P ∘ (hf.1.1.homeomorph f).symm) (f '' Ω) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨C, s, hs, hC⟩ := hP z hz
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hΩ.mem_nhds hz))
  obtain ⟨E, hE, hEP⟩ := (hC.mono fun y hy => (hrs hy).1).extend_finite_dimension
  obtain ⟨lx, ly, hG⟩ := weakGradient_comp_inverse hf hE
  set g : ℂ → ℂ := ⇑(hf.1.1.homeomorph f).symm with hg
  have gc : Continuous g := (hf.1.1.homeomorph f).continuous_symm
  have hV : IsOpen (g ⁻¹' Metric.ball z r) := Metric.isOpen_ball.preimage gc
  have hzV : f z ∈ g ⁻¹' Metric.ball z r := by
    change g (f z) ∈ Metric.ball z r
    rw [show g (f z) = z from (hf.1.1.homeomorph f).symm_apply_apply z]
    exact Metric.mem_ball_self hr
  have hae : ∀ᵐ w, w ∈ g ⁻¹' Metric.ball z r → fderiv ℝ (E ∘ g) w 1 + I * fderiv ℝ (E ∘ g) w I = 0 := by
    filter_upwards [ae_inverse hf hf.ae_differentiableAt, ae_inverse hf hf.1.2, ae_inverse hf hf.2.2, ae_inverse hf hE.ae_differentiableAt,
      ae_inverse hf hB] with w h1 h2 h3 h4 h5 hw
    refine dzbar_comp_inverse hf h1 h2 h3 h4 ?_
    have hEq : E =ᶠ[𝓝 (g w)] P := by filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy using (hEP hy).symm
    have e : fderiv ℝ E ((hf.1.1.homeomorph f).symm w) = fderiv ℝ P ((hf.1.1.homeomorph f).symm w) := hEq.fderiv_eq
    have h6 := h5 (hrs hw).2
    simp only [dz, dzbar] at h6 ⊢
    rw [e]
    exact h6
  have hw := weyl_lemma_on hV (hE.continuous.comp gc).continuousOn ⟨hG.1.mono (subset_univ _), hG.2.mono (subset_univ _)⟩
    (lx.locallyIntegrableOn _) (ly.locallyIntegrableOn _) hae
  refine ((hw.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hV.mem_nhds hzV] with w hw using hEP hw

end Bolza.PaperSkeleton.ThetaChart.ConformalFactor

#print axioms Bolza.PaperSkeleton.ThetaChart.ConformalFactor.ae_inverse
#print axioms Bolza.PaperSkeleton.ThetaChart.ConformalFactor.weakGradient_comp_inverse
#print axioms Bolza.PaperSkeleton.ThetaChart.ConformalFactor.differentiableOn_comp_inverse
