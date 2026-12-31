/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Surface
import Bolza.KYBall.BeltramiBounds
import Bolza.LocalMaximalityCurveFullEnergy

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaResponseCurvatureEnergy

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped Manifold ContDiff ENNReal
open Matrix

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "k" => Statement.k G x y

private theorem density_lower (ν a : ℂ) (K : ℝ) (hν : ‖ν‖ ≤ K) (hK : K < 1) :
    ((1 - K) / (1 + K)) * (4 * ‖a‖ ^ 2) ≤ NonlinearEnergy.density ν a := by
  let v : Fin 2 → ℝ := ![2 * a.re, -(2 * a.im)]
  have hv : BeltramiBounds.covector v = a := by
    apply Complex.ext <;> simp [v, BeltramiBounds.covector] <;> ring
  have hvnorm : v ⬝ᵥ v = 4 * ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [v, dotProduct, Fin.sum_univ_two] <;> ring
  have hc := (BeltramiBounds.C_quadratic_bounds ν (hν.trans_lt hK) v).1
  rw [BeltramiBounds.C_quadratic_eq_density ν (hν.trans_lt hK), hv, hvnorm] at hc
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hc
  apply (div_le_div_iff₀ (by linarith [norm_nonneg ν] : 0 < 1 + K)
    (by positivity : 0 < 1 + ‖ν‖)).mpr
  nlinarith

theorem energy_lower (forms : Surface.Forms A m) (u : Reference.H1 G A) :
    ((1 - k) / (1 + k)) * Reference.energy G A u u ≤ forms.Q u u := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  obtain ⟨D, hD, hraw, hbase, _, _, _⟩ :=
    LocalMaximalityCurveFullEnergy.energy_admission MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled G.projection G.localDiffeo G.pullback G.group G.disjoint G.quotient
      G.projection_eq A
  rw [← hbase u, forms.q_eq]
  have he : Surface.energyIntegral A x y u u =
      NonlinearEnergy.energy μ (T3NativeFullEnergy.nativeMu G x y) (D u) := by
    apply integral_congr_ae
    filter_upwards [hraw u] with p hp
    change NativeEnergyExpansion.kraw G A x y u u p =
      NonlinearEnergy.density (T3NativeFullEnergy.nativeMu G x y p) (D u p)
    rw [NativeEnergyExpansion.kraw_density, hp]
  rw [he, GradientForm.energy, NonlinearEnergy.energy, ← integral_const_mul, ← integral_const_mul]
  have hk1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hn : Integrable (fun p => ‖D u p‖ ^ 2) μ :=
    (hD u).integrable_norm_pow (by norm_num)
  have hd := NonlinearEnergy.density_integrable ENNReal.toReal_nonneg hk1
    hi.2.2.2.1 (Statement.ae_le_k G hS x y) (hD u)
  apply integral_mono_ae ((hn.const_mul 4).const_mul _) hd
  filter_upwards [Statement.ae_le_k G hS x y] with p hp
  exact density_lower _ _ k hp hk1

theorem diagonal_integrable {hS : S_B}
    {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1} (u : Reference.H1 G A) :
    Integrable (Surface.energyDensity (x := x) (y := y) A u u) μ := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  obtain ⟨D, hD, hraw, _, _, _, _⟩ :=
    LocalMaximalityCurveFullEnergy.energy_admission MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled G.projection G.localDiffeo G.pullback G.group G.disjoint G.quotient
      G.projection_eq A
  apply (NonlinearEnergy.density_integrable ENNReal.toReal_nonneg
    ((Statement.k_le_bound G hS x y).trans_lt hs) hi.2.2.2.1
    (Statement.ae_le_k G hS x y) (hD u)).congr
  filter_upwards [hraw u] with p hp
  change NonlinearEnergy.density (T3NativeFullEnergy.nativeMu G x y p) (D u p) =
    NativeEnergyExpansion.kraw G A x y u u p
  rw [NativeEnergyExpansion.kraw_density, hp]

theorem diagonal_nonneg {hS : S_B}
    {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1} (u : Reference.H1 G A) :
    ∀ᵐ p ∂μ, 0 ≤ Surface.energyDensity (x := x) (y := y) A u u p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceH1.scalarNormedGroup G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  letI := ThinPartSourceH1.scalarNormedSpace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  filter_upwards [Statement.ae_le_k G hS x y] with p hp
  change 0 ≤ NativeEnergyExpansion.kraw G A x y u u p
  rw [NativeEnergyExpansion.kraw_density]
  have hsmall := hp.trans_lt ((Statement.k_le_bound G hS x y).trans_lt hs)
  exact (mul_nonneg (div_nonneg (sub_nonneg.mpr hsmall.le) (by positivity))
    (by positivity)).trans (NonlinearEnergy.density_bounds_self _ _ hsmall).1

theorem rayleigh (u : Reference.H1 G A)
    (hzero : (∫ p, Reference.value G A u p ∂μ) = 0) :
    BolzaSpectralInput.lambdaB G A * ‖Reference.value G A u‖ ^ 2 ≤
      Reference.energy G A u u := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [Reference.energy, LocalMaximalitySourceRayleigh.energy_apply]
  exact ThinPartSourceThin.firstValue_bound G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A u hzero

end Bolza.KYBall.AreaResponseCurvatureEnergy
