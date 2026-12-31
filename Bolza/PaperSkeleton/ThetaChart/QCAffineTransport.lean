/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
import RiemannDynamics.QC.Equivalence
import RiemannDynamics.QC.MRMT.Uniqueness
import RiemannDynamics.QC.GeometricToAnalytic.InfinitesimalModulus

/-! The affine Beltrami lemmas of RiemannDynamics `afb723fcbf6c`.
The port keeps the same analytic QC definition and measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory RiemannDynamics
open scoped ENNReal

namespace Bolza.PaperSkeleton.ThetaChart.QCAffineTransport

/-- The Beltrami equation only sees the coefficient almost everywhere: coefficients that agree
a.e. have the same quasiconformal solutions. -/
theorem IsQCAnalytic.congr_coeff {f : ℂ → ℂ} {b b' : BeltramiCoeff}
    (hf : IsQCAnalytic f b) (h : b.μ =ᵐ[volume] b'.μ) : IsQCAnalytic f b' := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3, h] with z hz hμ
  rw [hz, hμ]

/-- A quasiconformal plane map is injective. -/
theorem IsQCAnalytic.injective {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) :
    Function.Injective f :=
  hf.1.1.bijective.injective

/-! ## Wirtinger chain rules -/

/-- Pointwise Wirtinger `∂` chain rule for precomposition with a map holomorphic at `z`. -/
theorem dz_comp_of_holomorphicAt {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hf : DifferentiableAt ℝ f (g z)) :
    dz (f ∘ g) z = dz f (g z) * deriv g z := by
  have h := dz_comp (differentiableAt_complex_iff_differentiableAt_real.mp hg).1 hf
  rw [dz_eq_deriv_of_differentiableAt hg, dzbar_eq_zero_of_differentiableAt hg] at h
  simpa [Function.comp_def] using h

/-- Pointwise Wirtinger `∂̄` chain rule for precomposition with a map holomorphic at `z`. -/
theorem dzbar_comp_of_holomorphicAt {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hf : DifferentiableAt ℝ f (g z)) :
    dzbar (f ∘ g) z = dzbar f (g z) * starRingEnd ℂ (deriv g z) := by
  have h := dzbar_comp (differentiableAt_complex_iff_differentiableAt_real.mp hg).1 hf
  rw [dz_eq_deriv_of_differentiableAt hg, dzbar_eq_zero_of_differentiableAt hg] at h
  simpa [Function.comp_def] using h

private theorem differentiableAt_of_comp_affine {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (x₀ z : ℂ) (h : DifferentiableAt ℝ (f ∘ affineMap c x₀) z) :
    DifferentiableAt ℝ f (affineMap c x₀ z) := by
  let inverse (w : ℂ) := (w - x₀) / c
  have hinv : DifferentiableAt ℂ inverse (affineMap c x₀ z) :=
    (differentiableAt_id.sub_const x₀).div_const c
  have harg : inverse (affineMap c x₀ z) = z := by
    change (affineMap c x₀ z - x₀) / c = z
    rw [affineMap_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ hc]
  have houter : DifferentiableAt ℝ (f ∘ affineMap c x₀) (inverse (affineMap c x₀ z)) :=
    harg.symm ▸ h
  have heq : (f ∘ affineMap c x₀) ∘ inverse = f := by
    funext w
    simp only [inverse, Function.comp_apply, affineMap_apply]
    rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  simpa only [heq] using houter.comp (affineMap c x₀ z) (hinv.restrictScalars ℝ)

/-- Wirtinger `∂` chain rule for precomposition with the affine map `z ↦ c z + x₀`. Where `f`
is not real-differentiable at the image point both sides are the junk value `0`. -/
theorem dz_comp_affine (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (x₀ z : ℂ) :
    dz (f ∘ affineMap c x₀) z = dz f (affineMap c x₀ z) * c := by
  have hAd : DifferentiableAt ℂ (affineMap c x₀) z := (affineMap_differentiable c x₀) z
  have hAderiv : deriv (affineMap c x₀) z = c := by
    have h0 : HasDerivAt (fun w : ℂ => c * w + x₀) c z := by
      simpa using ((hasDerivAt_id z).const_mul c).add_const x₀
    exact h0.deriv
  by_cases hf : DifferentiableAt ℝ f (affineMap c x₀ z)
  · rw [dz_comp_of_holomorphicAt hAd hf, hAderiv]
  · have hnd : ¬ DifferentiableAt ℝ (f ∘ affineMap c x₀) z :=
      fun h => hf (differentiableAt_of_comp_affine hc x₀ z h)
    simp only [dz, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hnd, zero_apply, mul_zero,
      sub_zero, zero_mul]

/-- Wirtinger `∂̄` chain rule for precomposition with the affine map `z ↦ c z + x₀`. -/
theorem dzbar_comp_affine (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (x₀ z : ℂ) :
    dzbar (f ∘ affineMap c x₀) z = dzbar f (affineMap c x₀ z) * starRingEnd ℂ c := by
  have hAd : DifferentiableAt ℂ (affineMap c x₀) z := (affineMap_differentiable c x₀) z
  have hAderiv : deriv (affineMap c x₀) z = c := by
    have h0 : HasDerivAt (fun w : ℂ => c * w + x₀) c z := by
      simpa using ((hasDerivAt_id z).const_mul c).add_const x₀
    exact h0.deriv
  by_cases hf : DifferentiableAt ℝ f (affineMap c x₀ z)
  · rw [dzbar_comp_of_holomorphicAt hAd hf, hAderiv]
  · have hnd : ¬ DifferentiableAt ℝ (f ∘ affineMap c x₀) z :=
      fun h => hf (differentiableAt_of_comp_affine hc x₀ z h)
    simp only [dzbar, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hnd, zero_apply, mul_zero,
      add_zero, zero_mul]


theorem IsQCAnalytic.affine_postcomp {f : ℂ → ℂ} {b : BeltramiCoeff}
    (hf : IsQCAnalytic f b) {a : ℂ} (ha : a ≠ 0) (β : ℂ) :
    IsQCAnalytic (fun z => a * f z + β) b := by
  obtain ⟨⟨hFhomeo, hFdet⟩, hFW12, hFbelt⟩ := hf
  have hFcont : Continuous f := hFhomeo.continuous
  have hFdiff : ∀ᵐ z : ℂ, DifferentiableAt ℝ f z := by
    filter_upwards [hFdet] with z hz
    by_contra hnd
    rw [det_fderiv_eq_wirtinger] at hz
    simp [dz, dzbar, fderiv_zero_of_not_differentiableAt hnd] at hz
  have hkey : ∀ᵐ z : ℂ, fderiv ℝ (fun w => a * f w + β) z = a • fderiv ℝ f z := by
    filter_upwards [hFdiff] with z hz
    have hfun : (fun w => a * f w + β) = fun w => (a • f) w + β := by
      funext w
      simp [smul_eq_mul]
    rw [hfun, fderiv_add_const, fderiv_const_smul hz a]
  have hdzs : ∀ᵐ z : ℂ, dz (fun w => a * f w + β) z = a * dz f z
      ∧ dzbar (fun w => a * f w + β) z = a * dzbar f z := by
    filter_upwards [hkey] with z hk
    constructor
    · simp only [dz, hk, smul_apply, smul_eq_mul]
      ring
    · simp only [dzbar, hk, smul_apply, smul_eq_mul]
      ring
  have hAhomeo : IsHomeomorph (fun z => a * f z + β) := by
    have h1 := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight β)).isHomeomorph
    have h2 : ⇑((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight β))
        = fun w : ℂ => a * w + β := by
      funext w
      simp [Homeomorph.trans_apply]
    rw [h2] at h1
    have h3 := h1.comp hFhomeo
    simpa [Function.comp_def] using h3
  have hAdet : ∀ᵐ z : ℂ, 0 < (fderiv ℝ (fun w => a * f w + β) z).det := by
    filter_upwards [hdzs, hFdet] with z hdw hd
    rw [det_fderiv_eq_wirtinger, hdw.1, hdw.2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub]
    rw [det_fderiv_eq_wirtinger] at hd
    exact mul_pos (pow_pos (norm_pos_iff.mpr ha) 2) hd
  have hAcont : Continuous fun z => a * f z + β :=
    (continuous_const.mul hFcont).add continuous_const
  have hLIofL2 : ∀ {w : ℂ → ℂ}, MemLpLocOn w 2 Set.univ → LocallyIntegrableOn w Set.univ := by
    intro w hw
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro Kc hKc
    have : IsFiniteMeasure (volume.restrict Kc) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp
      ((hw Kc (Set.subset_univ _) hKc).mono_exponent (by norm_num))
  obtain ⟨hFloc, gx, gy, hFgrad, hgx, hgy⟩ := hFW12
  have hconst : ∀ v : ℂ, HasWeakDirDeriv v (fun _ : ℂ => (0 : ℂ)) (fun _ : ℂ => β)
      Set.univ := by
    intro v
    have h := HasWeakDirDeriv.of_contDiffOn (v := v) isOpen_univ (contDiffOn_const (c := β))
    have hzero : (fun z : ℂ => (fderiv ℝ (fun _ : ℂ => β) z) v) = fun _ => (0 : ℂ) := by
      funext z
      rw [(hasFDerivAt_const β z).fderiv]
      simp
    rwa [hzero] at h
  have hLIaf : LocallyIntegrableOn (fun z => a * f z) Set.univ :=
    (continuous_const.mul hFcont).locallyIntegrable.locallyIntegrableOn _
  have hLIc : LocallyIntegrableOn (fun _ : ℂ => β) Set.univ :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have hLI0 : LocallyIntegrableOn (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    continuous_const.locallyIntegrable.locallyIntegrableOn _
  have hgax : MemLpLocOn (fun z => a * gx z) 2 Set.univ :=
    fun Kc hs hKc => (hgx Kc hs hKc).const_mul a
  have hgay : MemLpLocOn (fun z => a * gy z) 2 Set.univ :=
    fun Kc hs hKc => (hgy Kc hs hKc).const_mul a
  have hgoalx : HasWeakDirDeriv 1 (fun z => a * gx z) (fun z => a * f z + β) Set.univ := by
    have h1 : HasWeakDirDeriv 1 (fun z => a * gx z) (fun z => a * f z) Set.univ := by
      simpa [smul_eq_mul] using HasWeakDirDeriv.const_smul a hFgrad.1
    have hsum := HasWeakDirDeriv.add h1 (hconst 1) hLIaf hLIc (hLIofL2 hgax) hLI0
    simpa using hsum
  have hgoaly : HasWeakDirDeriv Complex.I (fun z => a * gy z) (fun z => a * f z + β)
      Set.univ := by
    have h1 : HasWeakDirDeriv Complex.I (fun z => a * gy z) (fun z => a * f z) Set.univ := by
      simpa [smul_eq_mul] using HasWeakDirDeriv.const_smul a hFgrad.2
    have hsum := HasWeakDirDeriv.add h1 (hconst Complex.I) hLIaf hLIc (hLIofL2 hgay) hLI0
    simpa using hsum
  have hAloc : MemLpLocOn (fun z => a * f z + β) 2 Set.univ := by
    intro Kc _ hKc
    have : IsFiniteMeasure (volume.restrict Kc) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hAcont.continuousOn
    refine MemLp.of_bound hAcont.aestronglyMeasurable.restrict C ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with z hz
    exact hC z hz
  have hAbelt : ∀ᵐ z : ℂ, dzbar (fun w => a * f w + β) z
      = b.μ z * dz (fun w => a * f w + β) z := by
    filter_upwards [hdzs, hFbelt] with z hdw hb
    rw [hdw.1, hdw.2, hb]
    ring
  exact ⟨⟨hAhomeo, hAdet⟩, ⟨hAloc, fun z => a * gx z, fun z => a * gy z, ⟨hgoalx, hgoaly⟩,
    hgax, hgay⟩, hAbelt⟩


private theorem map_affine_volume {c : ℂ} (hc : c ≠ 0) (x₀ : ℂ) :
    Measure.map (fun z : ℂ => c * z + x₀) volume =
      ENNReal.ofReal ((Complex.normSq c)⁻¹) • volume := by
  have hns : (0 : ℝ) < Complex.normSq c := Complex.normSq_pos.mpr hc
  have hMapp : ⇑((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) = fun w : ℂ => c * w := rfl
  have hFD : HasFDerivAt (fun w : ℂ => c * w)
      ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) 0 := by
    have h := ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ).hasFDerivAt (x := 0)
    rwa [hMapp] at h
  have hdet2 : (fderiv ℝ (fun w : ℂ => c * w) 0).det = Complex.normSq c := by
    have hdiff : DifferentiableAt ℂ (fun w : ℂ => c * w) 0 := by fun_prop
    rw [det_fderiv_eq_wirtinger, dzbar_eq_zero_of_differentiableAt hdiff,
      dz_eq_deriv_of_differentiableAt hdiff]
    have hd : deriv (fun w : ℂ => c * w) 0 = c := by
      simp
    rw [hd]
    simp [Complex.normSq_eq_norm_sq]
  have hdetL : LinearMap.det
      ((((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      = Complex.normSq c := by
    rw [hFD.fderiv] at hdet2
    exact hdet2
  have hmapmul : Measure.map (fun w : ℂ => c * w) volume
      = ENNReal.ofReal ((Complex.normSq c)⁻¹) • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := ((((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      (by rw [hdetL]; exact ne_of_gt hns)
    rw [hdetL, abs_of_pos (inv_pos.mpr hns)] at h
    exact h
  have hmap : Measure.map (fun z : ℂ => c * z + x₀) volume
      = ENNReal.ofReal ((Complex.normSq c)⁻¹) • volume := by
    have hcm : Measurable fun w : ℂ => c * w := measurable_id.const_mul c
    have hcomp : (fun z : ℂ => c * z + x₀) = (fun y : ℂ => y + x₀) ∘ fun w : ℂ => c * w := rfl
    have hAdd : AEMeasurable (fun z : ℂ => z + x₀) (volume : Measure ℂ) :=
      (measurable_add_const x₀).aemeasurable
    rw [hcomp, ← Measure.map_map (measurable_add_const x₀) hcm, hmapmul, Measure.map_smul,
      (measurePreserving_add_right (volume : Measure ℂ) x₀).map_eq]
    all_goals exact hAdd
  exact hmap

/-- The essential supremum bound of the affine pullback coefficient
`z ↦ μ(c z + x₀) · (c̄ / c)`: the unimodular factor and the volume-scaling change of variable
preserve the essential supremum. -/
theorem BeltramiCoeff.pullbackAffine_bound (b : BeltramiCoeff) {c : ℂ} (hc : c ≠ 0)
    (x₀ : ℂ) :
    eLpNormEssSup (fun z => b.μ (c * z + x₀) * (starRingEnd ℂ c / c)) volume < 1 := by
  have hns := Complex.normSq_pos.mpr hc
  have hmap := map_affine_volume hc x₀
  have hu1 : ‖starRingEnd ℂ c / c‖ₑ = 1 := by
    rw [← ofReal_norm, norm_div, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.mpr hc), ENNReal.ofReal_one]
  have key : eLpNormEssSup (fun z : ℂ => b.μ (c * z + x₀) * (starRingEnd ℂ c / c)) volume
      = eLpNormEssSup b.μ volume := by
    rw [eLpNormEssSup_eq_essSup_enorm, eLpNormEssSup_eq_essSup_enorm]
    have hfun : (fun z : ℂ => ‖b.μ (c * z + x₀) * (starRingEnd ℂ c / c)‖ₑ)
        = (fun w : ℂ => ‖b.μ w‖ₑ) ∘ fun z : ℂ => c * z + x₀ := by
      funext z
      simp only [Function.comp_apply, enorm_mul, hu1, mul_one]
    rw [hfun, ← essSup_map_measure (b.measurable.enorm.aemeasurable)
        (((measurable_id'.const_mul c).add_const x₀).aemeasurable), hmap,
      essSup_ennreal_smul_measure (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hns)))]
  rw [key]
  exact b.bound

/-- The pullback of a Beltrami coefficient under the affine map `z ↦ c z + x₀`: the
coefficient of `f ∘ (c · + x₀)` when `μ` is the coefficient of `f`. -/
noncomputable def BeltramiCoeff.pullbackAffine (b : BeltramiCoeff) {c : ℂ} (hc : c ≠ 0)
    (x₀ : ℂ) : BeltramiCoeff where
  μ := fun z => b.μ (c * z + x₀) * (starRingEnd ℂ c / c)
  measurable := (b.measurable.comp ((measurable_id.const_mul c).add_const x₀)).mul_const _
  bound := BeltramiCoeff.pullbackAffine_bound b hc x₀

private theorem analytic_comp_affine_exists {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b)
    {c : ℂ} (hc : c ≠ 0) (x₀ : ℂ) :
    ∃ b', IsQCAnalytic (f ∘ affineMap c x₀) b' := by
  -- the geometric round trip supplies the homeomorphism, orientation and Sobolev data
  have hm0 := b.normInf_nonneg
  have hm1 := b.normInf_lt_one
  have hK1 : 1 ≤ b.K := b.one_le_K
  have hbnd : b.normInf ≤ (b.K - 1) / (b.K + 1) := by
    have hden : (0 : ℝ) < 1 - b.normInf := by linarith
    have hKval : b.K = (1 + b.normInf) / (1 - b.normInf) := rfl
    have hKeq : b.K * (1 - b.normInf) = 1 + b.normInf := by
      rw [hKval, div_mul_cancel₀ _ (ne_of_gt hden)]
    have hKpos : (0 : ℝ) < b.K + 1 := by linarith
    rw [le_div_iff₀ hKpos]
    nlinarith [hKeq]
  have hgeo : IsQCGeometric f b.K := isQCGeometric_of_isQCAnalytic hK1 hbnd hf
  have hgeoA : IsQCGeometric (f ∘ affineMap c x₀) b.K := isQCGeometric_comp_affine hgeo hc x₀
  obtain ⟨b', _, hb'⟩ := isQCAnalytic_of_isQCGeometric hK1 hgeoA
  exact ⟨b', hb'⟩

private theorem comp_affine_equation {f : ℂ → ℂ} {b : BeltramiCoeff}
    (hf : IsQCAnalytic f b) {c : ℂ} (hc : c ≠ 0) (x₀ : ℂ) :
    ∀ᵐ z : ℂ, dzbar (f ∘ affineMap c x₀) z =
      (BeltramiCoeff.pullbackAffine b hc x₀).μ z * dz (f ∘ affineMap c x₀) z := by
  -- the affine map is quasi-measure-preserving: its pushforward is a scaled volume
  have hmap := map_affine_volume hc x₀
  have hqmp : QuasiMeasurePreserving (fun z : ℂ => c * z + x₀) (volume : Measure ℂ) (volume : Measure ℂ) :=
    ⟨((measurable_id'.const_mul c).add_const x₀).aemeasurable, by
      rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  have hEq : ∀ᵐ w ∂(volume : Measure ℂ), dzbar f w = b.μ w * dz f w := hf.2.2
  have hbelt := hqmp.ae (p := fun w : ℂ => dzbar f w = b.μ w * dz f w) hEq
  filter_upwards [hbelt] with z hz
  rw [dzbar_comp_affine f hc x₀ z, dz_comp_affine f hc x₀ z]
  have hμ : (BeltramiCoeff.pullbackAffine b hc x₀).μ z = b.μ (c * z + x₀) * (starRingEnd ℂ c / c) := rfl
  rw [hμ, affineMap_apply, hz]
  have hcancel : starRingEnd ℂ c / c * c = starRingEnd ℂ c :=
    div_mul_cancel₀ _ hc
  calc
    _ = b.μ (c * z + x₀) * dz f (c * z + x₀) * (starRingEnd ℂ c / c * c) := by
      rw [hcancel]
    _ = _ := by ring

theorem isQCAnalytic_comp_affine {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b)
    {c : ℂ} (hc : c ≠ 0) (x₀ : ℂ) :
    IsQCAnalytic (f ∘ affineMap c x₀) (BeltramiCoeff.pullbackAffine b hc x₀) := by
  obtain ⟨b', hb'⟩ := analytic_comp_affine_exists hf hc x₀
  exact ⟨hb'.1, hb'.2.1, comp_affine_equation hf hc x₀⟩

/-- The zero Beltrami coefficient. -/
noncomputable def BeltramiCoeff.zero : BeltramiCoeff where
  μ := 0
  measurable := measurable_const
  bound := by rw [eLpNormEssSup_zero]; exact zero_lt_one

/-- The identity is quasiconformal with the zero Beltrami coefficient. -/
theorem isQCAnalytic_id : IsQCAnalytic id BeltramiCoeff.zero := by
  have hcont2 : ∀ g : ℂ → ℂ, Continuous g → MemLpLocOn g 2 Set.univ := by
    intro g hg K _ hK
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    have hbound : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C := by
      rw [ae_restrict_iff' hK.measurableSet]
      exact Filter.Eventually.of_forall hC
    exact (memLp_top_of_bound hg.aestronglyMeasurable C hbound).mono_exponent le_top
  refine ⟨⟨IsHomeomorph.id, ?_⟩, ⟨hcont2 id continuous_id, ?_⟩, ?_⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [fderiv_id]
    have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
    rw [h1]
    exact one_pos
  · refine ⟨fun _ => 1, fun _ => Complex.I, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h := HasWeakDirDeriv.of_contDiffOn (v := (1 : ℂ)) isOpen_univ
        (contDiffOn_id : ContDiffOn ℝ 1 (id : ℂ → ℂ) Set.univ)
      have heq : (fun z : ℂ => (fderiv ℝ (id : ℂ → ℂ) z) 1) = fun _ : ℂ => (1 : ℂ) := by
        funext z
        rw [fderiv_id]
        rfl
      rwa [heq] at h
    · have h := HasWeakDirDeriv.of_contDiffOn (v := Complex.I) isOpen_univ
        (contDiffOn_id : ContDiffOn ℝ 1 (id : ℂ → ℂ) Set.univ)
      have heq : (fun z : ℂ => (fderiv ℝ (id : ℂ → ℂ) z) Complex.I)
          = fun _ : ℂ => Complex.I := by
        funext z
        rw [fderiv_id]
        rfl
      rwa [heq] at h
    · exact hcont2 (fun _ => 1) continuous_const
    · exact hcont2 (fun _ => Complex.I) continuous_const
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 : dzbar id z = 0 :=
      dzbar_eq_zero_of_differentiableAt (differentiable_id.differentiableAt)
    rw [h0]
    simp [BeltramiCoeff.zero]

end Bolza.PaperSkeleton.ThetaChart.QCAffineTransport

#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.IsQCAnalytic.congr_coeff
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.IsQCAnalytic.injective
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.dz_comp_affine
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.dzbar_comp_affine
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.IsQCAnalytic.affine_postcomp
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.BeltramiCoeff.pullbackAffine_bound
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.isQCAnalytic_comp_affine
#print axioms Bolza.PaperSkeleton.ThetaChart.QCAffineTransport.isQCAnalytic_id
