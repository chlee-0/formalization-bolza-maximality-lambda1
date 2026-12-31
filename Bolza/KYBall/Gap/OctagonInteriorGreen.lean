/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Gap.GroundStateWeak
import Bolza.NativeChamberConformalUniqueness
import Bolza.SpectralTrace.EigenGradientTestGradient

/-! Localize the actual native Green identity to a region for smooth
tests whose topological support avoids its exterior almost everywhere.
Compactly supported smooth tests in a developed octagon satisfy this
support condition directly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Gap.OctagonInteriorGreen

open Bundle GluedCurve MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance sourceCompact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "lift" => Reference.lift G A
local notation "val" => Reference.value G A
local notation "pairing" => GroundStateWeak.pairing G A
local notation "Δn" => NativeChamberConformalUniqueness.laplacian G
local notation "μ" => (BolzaSpectralInput.nativeVolume G : Measure Space)

private theorem smooth_global_green (h : Space → ℝ) (hh : Reference.Smooth h)
    (t : Reference.H1 G A) :
    Integrable (fun y => Δn h y * val t y) μ ∧
      (∫ y, pairing (lift h hh) t y ∂μ) = ∫ y, Δn h y * val t y ∂μ := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let hhReal := ThinPartRealModel.scalar_smooth h hh
  let u := ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A h hhReal
  let f : Lp ℝ 2 μ := ThinPartSourceOperator.laplace G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A u
  have hlift : ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u = lift h hh := by
    apply Subtype.ext
    calc
      _ = u.val := ThinPartSourceOperator.h1Lift_value G.group G.disjoint
        G.projection G.quotient G.projection_eq G.localDiffeo HG A u
      _ = ThinPartSourceSmooth.value G.group G.disjoint G.projection G.quotient
          G.projection_eq G.localDiffeo HG h hhReal :=
        ThinPartSourceSmooth.element_value G.group G.disjoint G.projection G.quotient
          G.projection_eq G.localDiffeo HG A h hhReal
      _ = _ := by
        apply Lp.ext
        have hSource : ∀ᵐ y ∂μ,
            ThinPartSourceSmooth.value G.group G.disjoint G.projection G.quotient
              G.projection_eq G.localDiffeo HG h hhReal y = h y :=
          ThinPartSourceSmooth.value_ae G.group G.disjoint G.projection G.quotient
            G.projection_eq G.localDiffeo HG h hhReal
        have hLift : ∀ᵐ y ∂μ, val (lift h hh) y = h y :=
          T3AxialBaseline.liftSmooth_ae G A h hh
        filter_upwards [hSource, hLift] with y hy hz
        exact hy.trans hz.symm
  have hGreen := ThinPartSourceOperator.laplace_weak G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A u t
  rw [hlift] at hGreen
  have hlap : ∀ᵐ y ∂μ, f y = Δn h y :=
    ThinPartSourceSmooth.laplace_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A h hhReal
  have hload : (fun y => inner ℝ (f y) (val t y)) =ᵐ[μ] fun y => Δn h y * val t y := by
    filter_upwards [hlap] with y hy
    simp [hy, Real.inner_apply, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f (val t)).congr hload, ?_⟩
  calc
    _ = inner ℝ f (val t) := hGreen
    _ = ∫ y, inner ℝ (f y) (val t y) ∂μ := L2.inner_def f (val t)
    _ = _ := integral_congr_ae hload

/-- The interior Green identity on the actual native volume. A compact
smooth test in the octagon interior gives the support premise by set inclusion. -/
theorem restricted_smooth_green (Ω : Set Space)
    (h t : Space → ℝ) (hh : Reference.Smooth h) (ht : Reference.Smooth t)
    (hsupport : ∀ᵐ y ∂μ, y ∉ Ω → y ∉ tsupport t) :
    IntegrableOn (fun y => Δn h y * val (lift t ht) y) Ω μ ∧
      (∫ y in Ω, pairing (lift h hh) (lift t ht) y ∂μ) =
        ∫ y in Ω, Δn h y * val (lift t ht) y ∂μ := by
  letI := gR
  obtain ⟨hi, hGreen⟩ := smooth_global_green G A h hh (lift t ht)
  have hgrad : ∀ᵐ y ∂μ, GroundStateWeak.gradient G A (lift t ht) y =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient t y :=
    T3AxialBaseline.liftSmooth_gradient G A t ht
  have hpair : ∀ᵐ y ∂μ, y ∉ Ω → pairing (lift h hh) (lift t ht) y = 0 := by
    filter_upwards [hsupport, hgrad] with y hs hd hy
    have hz := SpectralTrace.EigenGradientTestGradient.smoothGrad_zero G t
      (ThinPartRealModel.scalar_smooth t ht) (q := y) (hs hy)
    change @inner ℝ (TangentSpace P y) _ (GroundStateWeak.gradient G A (lift h hh) y)
      (GroundStateWeak.gradient G A (lift t ht) y) = 0
    rw [hd, hz, inner_zero_right]
  have hval : ∀ᵐ y ∂μ, val (lift t ht) y = t y :=
    T3AxialBaseline.liftSmooth_ae G A t ht
  have hload : ∀ᵐ y ∂μ, y ∉ Ω → Δn h y * val (lift t ht) y = 0 := by
    filter_upwards [hsupport, hval] with y hs hv hy
    rw [hv, image_eq_zero_of_notMem_tsupport (hs hy), mul_zero]
  exact ⟨hi.integrableOn, (setIntegral_eq_integral_of_ae_compl_eq_zero hpair).trans
    (hGreen.trans (setIntegral_eq_integral_of_ae_compl_eq_zero hload).symm)⟩

end Bolza.KYBall.Gap.OctagonInteriorGreen
