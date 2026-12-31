/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinWeightCoordinates
import Bolza.KYBall.JoinTrialMean

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinWeightAdmission

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily Budgets
open scoped Manifold ContDiff BigOperators

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
  {x y : Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs}

private theorem c_pos (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    0 < c G x y := by
  have hk0 : 0 ≤ Statement.k G x y := ENNReal.toReal_nonneg
  have hk1 := (Statement.k_le_bound G hS x y).trans_lt hs
  unfold c
  nlinarith only [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + Statement.k G x y by linarith)]

private theorem density_measurable (m : MemberCover G x y hS hs) :
    Measurable (Surface.density m) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  exact LocalMaximalityCurveDensityTransport.areaRatio_measurable (Surface.localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi (T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1
    G.projection m.prh G.localDiffeo m.smh G.pullback m.hgh
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective _ _ _ G.projection_eq)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective _ _ _ m.eph)

private theorem reference_square (u : Reference.H1 G A) :
    Reference.mass G A u u =
      ∫ p, Reference.value G A u p * Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G := by
  change inner ℝ (Reference.value G A u) (Reference.value G A u) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun p => Real.inner_apply (Reference.value G A u p) (Reference.value G A u p)

private theorem reference_mass_symm (u v : Reference.H1 G A) :
    Reference.mass G A u v = Reference.mass G A v u := by
  change inner ℝ (Reference.value G A u) (Reference.value G A v) =
    inner ℝ (Reference.value G A v) (Reference.value G A u)
  exact real_inner_comm _ _

private theorem member_mass_symm (forms : Surface.Forms A m) (u v : Reference.H1 G A) :
    forms.mass u v = forms.mass v u := by
  rw [forms.mass_eq u v, forms.mass_eq v u]
  unfold Surface.massIntegral
  exact integral_congr_ae (ae_of_all _ fun p =>
    congrArg (fun z : ℝ => Surface.density m p * z)
      (mul_comm (Reference.value G A u p) (Reference.value G A v p)))

private theorem reference_total_pos (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    0 < Reference.mass G A (Reference.one G A) (Reference.one G A) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact LocalMaximalitySourceRayleigh.mass_one_pos G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A

private theorem density_lower (forms : Surface.Forms A m) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, c G x y ≤ Surface.density m p := by
  filter_upwards [forms.lower, Statement.ae_le_k G hS x y] with p hl hk
  apply le_trans _ hl
  unfold c Surface.w
  have hk0 : 0 ≤ Statement.k G x y := ENNReal.toReal_nonneg
  have hsq := mul_nonneg (sub_nonneg.mpr hk)
    (add_nonneg (norm_nonneg (T3NativeFullEnergy.nativeMu G x y p)) hk0)
  nlinarith only [hsq]

private theorem mass_diagonal_bounds (forms : Surface.Forms A m) (u : Reference.H1 G A) :
    c G x y * Reference.mass G A u u ≤ forms.mass u u ∧
      forms.mass u u ≤ (c G x y)⁻¹ * Reference.mass G A u u := by
  let μ := BolzaSpectralInput.nativeVolume G
  let f := Reference.value G A u
  let q : Space → ℝ := fun p => f p * f p
  have hq : Integrable q μ := (Lp.memLp f).integrable_mul (Lp.memLp f)
  have hD : Integrable (fun p => Surface.density m p * q p) μ := by
    apply (hq.const_mul (c G x y)⁻¹).mono' ((density_measurable m).aestronglyMeasurable.mul
      hq.aestronglyMeasurable)
    filter_upwards [density_lower forms, forms.upper] with p hl hu
    have hq0 : 0 ≤ q p := mul_self_nonneg _
    change ‖Surface.density m p * q p‖ ≤ (c G x y)⁻¹ * q p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((c_pos (G := G) hS hs).le.trans hl) hq0)]
    exact mul_le_mul_of_nonneg_right hu hq0
  rw [reference_square, forms.mass_eq u u]
  change c G x y * (∫ p, q p ∂μ) ≤ (∫ p, Surface.density m p * q p ∂μ) ∧
    (∫ p, Surface.density m p * q p ∂μ) ≤ (c G x y)⁻¹ * (∫ p, q p ∂μ)
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hq.const_mul _) hD
    filter_upwards [density_lower forms] with p hp
    change c G x y * q p ≤ Surface.density m p * q p
    exact mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)
  · apply integral_mono_ae hD (hq.const_mul _)
    filter_upwards [forms.upper] with p hp
    change Surface.density m p * q p ≤ (c G x y)⁻¹ * q p
    exact mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)

private theorem centered_lower (forms : Surface.Forms A m) (u : Reference.H1 G A) :
    c G x y * SchurMass.form (Reference.mass G A) (Reference.one G A) u u ≤
      SchurMass.form forms.mass (Reference.one G A) u u := by
  let M := Reference.mass G A
  let o := Reference.one G A
  let z := SchurMass.center forms.mass o u
  have ht := reference_total_pos G A
  have hmin := SchurMass.minimum M o reference_mass_symm ht u (forms.mass o u / forms.mass o o)
  calc
    _ ≤ c G x y * M z z := mul_le_mul_of_nonneg_left hmin (c_pos (G := G) hS hs).le
    _ ≤ forms.mass z z := (mass_diagonal_bounds forms z).1
    _ = _ := rfl

private theorem centered_upper (forms : Surface.Forms A m) (u : Reference.H1 G A) :
    c G x y * SchurMass.form forms.mass (Reference.one G A) u u ≤ Reference.mass G A u u := by
  let o := Reference.one G A
  have hc := c_pos (G := G) hS hs
  have htotal : 0 < forms.mass o o :=
    (mul_pos hc (reference_total_pos G A)).trans_le (mass_diagonal_bounds forms o).1
  have hmin := SchurMass.minimum forms.mass o (member_mass_symm forms) htotal u 0
  simp only [zero_smul, sub_zero] at hmin
  calc
    _ ≤ c G x y * forms.mass u u := mul_le_mul_of_nonneg_left hmin hc.le
    _ ≤ c G x y * ((c G x y)⁻¹ * Reference.mass G A u u) :=
      mul_le_mul_of_nonneg_left (mass_diagonal_bounds forms u).2 hc.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private theorem reference_centered_pair (P : Inputs.Frame G A) (x e : Triple)
    (hzero : ∀ i, Reference.mass G A (Reference.one G A) (trial P x i) = 0) :
    WeightedTrace.pair (W e) (SchurMass.form (Reference.mass G A) (Reference.one G A))
      (trial P x) = trialRefMass P x e := by
  unfold trialRefMass WeightedTrace.pair
  simp only [SchurMass.form_apply _ _ reference_mass_symm (reference_total_pos G A).ne',
    hzero, zero_mul, zero_div, sub_zero]

private theorem reference_budget (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (x e : Triple) (he : euclideanNorm e ≤ 1) (hx : TraceQuadSlot.sq x ≤ 9 / 100)
    (hgram : trialRefMass P x e = 3 + Inputs.NZ P 0 * h x e) :
    0 < trialRefMass P x e ∧ trialRefMass P x e ≤ 3.05 := by
  have hx0 : 0 ≤ TraceQuadSlot.sq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hquad := (abs_le.mp (JoinWeightCoordinates.abs_quad_le e x))
  have heq := mul_le_mul_of_nonneg_right he hx0
  rw [one_mul] at heq
  have hh0 : 0 ≤ h x e := by unfold h; linarith only [hquad.2, heq, hx0]
  have hh1 : h x e ≤ (3 / 2 : ℝ) * (9 / 100) := by
    unfold h
    linarith only [hquad.1, heq, hx]
  obtain ⟨hnz0, hnz1⟩ := inp.correctorMass 0
  rw [hgram]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ Inputs.NZ P 0 by linarith) hh0]
  · have hprod := mul_le_mul hnz1.le hh1 hh0 (by norm_num : (0 : ℝ) ≤ 0.337)
    linarith only [hprod]

private theorem weight_admission_of_gram_and_mean (forms : Surface.Forms A m)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (hx : TraceQuadSlot.sq x ≤ 9 / 100)
    (hzero : ∀ i, Reference.mass G A (Reference.one G A) (trial P x i) = 0)
    (hgram : ∀ e : Triple, euclideanNorm e ≤ 1 →
      trialRefMass P x e = 3 + Inputs.NZ P 0 * h x e) :
    WeightAdmission forms P := by
  intro e he
  have hpsd := JoinWeightCoordinates.psd e he
  have htrace := JoinWeightCoordinates.trace_eq e
  have hlo := WeightedTrace.le_weighted hpsd
    (SchurMass.form (Reference.mass G A) (Reference.one G A))
    (SchurMass.form forms.mass (Reference.one G A)) (trial P x) (c G x y) (centered_lower forms)
  have hhi := WeightedTrace.le_weighted hpsd
    (SchurMass.form forms.mass (Reference.one G A))
    (Reference.mass G A) (trial P x) (c G x y) (centered_upper forms)
  rw [reference_centered_pair P x e hzero] at hlo
  obtain ⟨hrefPos, hrefCap⟩ := reference_budget P inp x e he hx (hgram e he)
  exact ⟨hpsd, htrace, (mul_pos (c_pos (G := G) hS hs) hrefPos).trans_le hlo, hhi.trans hrefCap⟩

/-- The KY weight admission on the actual member, conditional on the native trial Gram identity. -/
theorem weight_admission_of_upstream (forms : Surface.Forms A m)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (hx : TraceQuadSlot.sq x ≤ 9 / 100)
    (hgram : ∀ e : Triple, euclideanNorm e ≤ 1 →
      trialRefMass P x e = 3 + Inputs.NZ P 0 * h x e) :
    WeightAdmission forms P :=
  weight_admission_of_gram_and_mean forms P inp hx (JoinTrialMean.trial_mean_zero P x) hgram

end Bolza.KYBall.JoinWeightAdmission
