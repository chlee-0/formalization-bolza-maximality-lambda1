/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Centering
import Bolza.KYBall.Surface
import Bolza.NativeMemberCoverZero

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.SurfaceTransport

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open LocalMaximalityCurveDensityTransport
open scoped Manifold ContDiff UpperHalfPlane ENNReal

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

private theorem density_upper {a w K : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : a ≤ 1 / (1 - K ^ 2)) (hK : 0 ≤ 1 / (1 - K ^ 2)) :
    a * (1 - w) ≤ (1 - K ^ 2)⁻¹ := by
  calc
    a * (1 - w) ≤ (1 / (1 - K ^ 2)) * (1 - w) :=
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hw1)
    _ ≤ (1 / (1 - K ^ 2)) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 hw) hK
    _ = (1 - K ^ 2)⁻¹ := by rw [mul_one, one_div]

theorem forms (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    (m : MemberCover G x y hS hs) : Nonempty (Surface.Forms A m) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold 𝓘(ℝ, ThinPartFermi.Plane) ω Space := ThinPartRealModel.analytic_manifold
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  let hSmall : ∀ p, ‖BeltramiEnergy.selected MeasurableFrame.canonicalCover
      (Surface.localMu G x y) p‖ < 1 := hi.2.2.1
  let k := Statement.k G x y
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hc : 0 < 1 - k ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
  let b := -Real.log (1 - k ^ 2) / 2
  have hb : 0 ≤ b := by
    have hn := Real.log_nonpos hc.le (sub_le_self 1 (sq_nonneg k))
    exact div_nonneg (neg_nonneg.mpr hn) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, F, _, _, hK, hPhysical⟩ :=
    LocalMaximalityCurvePhiMinorant.minorant_transport (Surface.localMu G x y)
      (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled m.phi hSmall G.projection m.prh G.localDiffeo m.smh
      G.pullback m.hgh G.group m.Γh G.disjoint m.hh G.quotient m.eh G.projection_eq m.eph
      m.hhol A m.Ah k hk hk1 (ConformalComparison.secant b)
      (ConformalComparison.secant_pos hb) hi.2.2.2.1 (Statement.ae_le_k G hS x y) rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, p0, _, hp0, hDensity⟩ := hPhysical
  obtain ⟨_, _, _, _, _, _, _, hWeak, _, _, hLower, _, hUpper, hMass, _, hWeights⟩ := hDensity
  obtain ⟨_, _, _, _, _, _, _, hOne, _⟩ := hWeights
  letI := LocalMaximalityModelMetric.bundle (gC := Surface.metric m)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry (Surface.metric m) m.prh m.smh m.hgh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle m.prh m.smh hg
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let K := LocalMaximalitySourceRayleigh.energyForm m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  let M := LocalMaximalitySourceRayleigh.massForm m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  let one := LocalMaximalitySourceRayleigh.one m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  let one0 := Reference.one G A
  have hpos := LocalMaximalitySourceRayleigh.mass_one_pos m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  refine ⟨⟨K.compl₁₂ F.toLinearMap F.toLinearMap, M.compl₁₂ F.toLinearMap F.toLinearMap,
    fun u v => (hK u v).2, fun u v => (hMass u v).2, ?_, hLower, ?_, p0, hp0, ?_, ?_⟩⟩
  · calc
      M (F one0) (F one0) = Surface.massIntegral A m one0 one0 := (hMass one0 one0).2
      _ = _ := Surface.massIntegral_one A m
  · filter_upwards [hUpper] with p hp
    have hw : ‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2 ≤ 1 :=
      sub_nonneg.mp (InverseMetric.denominator_pos _ (hi.2.2.1 p)).le
    exact density_upper (sq_nonneg _) hw hp (one_div_nonneg.mpr hc.le)
  · intro v
    calc
      K (F p0) (F v) = ∫ p, (1 - Surface.density m p) * Reference.value G A v p
          ∂BolzaSpectralInput.nativeVolume G := (hWeak v).2.1
      _ = _ := (Surface.curvatureLoad_eq A m v).symm
  · exact Centering.pullback_bound F.toLinearMap M K one0 one (memberLambda m)
      hOne hpos.ne'
      (LocalMaximalitySourceRayleigh.centered_energy m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah)
      (LocalMaximalitySourceRayleigh.variational m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah)

/-- The existing zero member instantiates K1 at the actual base surface. -/
theorem baseline_forms (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) :
    Nonempty (Surface.Forms A (NativeMemberCoverZero.baseline G hS)) :=
  forms G A (NativeMemberCoverZero.baseline G hS)

end Bolza.KYBall.SurfaceTransport
