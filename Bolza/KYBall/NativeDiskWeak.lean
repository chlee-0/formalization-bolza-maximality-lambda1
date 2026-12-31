/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.DiskEmbedding
import Bolza.KYBall.Gap.OctagonInteriorGreen

/-! Restriction of the native weak equation to a supported test on
an embedded disk, with the hyperbolic volume on its lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeDiskWeak

open Bundle GluedCurve MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

open WPNativeBolzaEvaluation (Geometry)
open Gap.GroundStateWeak (gradient pairing)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "lift" => Reference.lift G A

/-- A smooth test supported inside an embedded disk gives the same weak
equation on the native surface and on its hyperbolic lift. -/
theorem energy_eq_iff_disk (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {r : ℝ} (hr : r ≤ 1) (u : H) (d : Space → ℝ) (hd : MemLp d 2 μ)
    (t : Space → ℝ) (ht : Reference.Smooth t)
    (hs : tsupport t ⊆ G.projection '' ball z r) :
    (Reference.energy G A u (lift t ht) = inner ℝ (hd.toLp d) (val (lift t ht))) ↔
      (∫ w in ball z r, pairing G A u (lift t ht) (G.projection w)) =
        ∫ w in ball z r, d (G.projection w) * t (G.projection w) := by
  letI := gR
  have hgrad : ∀ᵐ y ∂μ, gradient G A (lift t ht) y =
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient t y :=
    T3AxialBaseline.liftSmooth_gradient G A t ht
  have hpairZero : ∀ᵐ y ∂μ, y ∉ G.projection '' ball z r →
      pairing G A u (lift t ht) y = 0 := by
    filter_upwards [hgrad] with y hg hy
    have hz := SpectralTrace.EigenGradientTestGradient.smoothGrad_zero G t
      (ThinPartRealModel.scalar_smooth t ht) (q := y) (fun h => hy (hs h))
    change @inner ℝ (TangentSpace P y) _ (gradient G A u y)
      (gradient G A (lift t ht) y) = 0
    rw [hg, hz, inner_zero_right]
  have hval : ∀ᵐ y ∂μ, val (lift t ht) y = t y := T3AxialBaseline.liftSmooth_ae G A t ht
  have hload : (fun y => inner ℝ (hd.toLp d y) (val (lift t ht) y)) =ᵐ[μ]
      fun y => d y * t y := by
    filter_upwards [hd.coeFn_toLp, hval] with y hy hv
    simp [hy, hv, mul_comm]
  have hloadZero : ∀ y, y ∉ G.projection '' ball z r → d y * t y = 0 := by
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), mul_zero]
  have hpair : Integrable (pairing G A u (lift t ht)) μ :=
    ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u (lift t ht)
  have hEnergy : (∫ y, pairing G A u (lift t ht) y ∂μ) =
      Reference.energy G A u (lift t ht) := by
    letI : CompactSpace Space := CurveAtlas.topology_model.1
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (T3NativeWPCover.surjective G)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun y : Space => TangentSpace P y) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    exact (LocalMaximalitySourceRayleigh.energy_apply G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u (lift t ht)).symm
  have hInner : inner ℝ (hd.toLp d) (val (lift t ht)) = ∫ y, d y * t y ∂μ :=
    (L2.inner_def _ _).trans (integral_congr_ae hload)
  rw [DiskEmbedding.disk_integral_eq G hG z hr hpair.aestronglyMeasurable,
    DiskEmbedding.disk_integral_eq G hG z hr
      ((L2.integrable_inner (𝕜 := ℝ) (hd.toLp d) (val (lift t ht))).congr hload).aestronglyMeasurable]
  change _ ↔ (∫ y in G.projection '' ball z r, pairing G A u (lift t ht) y ∂μ) =
      ∫ y in G.projection '' ball z r, d y * t y ∂μ
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hpairZero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hloadZero, hEnergy, hInner]

/-- Localize the weak equation to a smooth test on an embedded unit disk. -/
theorem weak_on_disk (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) (u : H) (d : Space → ℝ) (hd : MemLp d 2 μ)
    (hweak : ∀ v : H, Reference.energy G A u v = inner ℝ (hd.toLp d) (val v))
    (t : Space → ℝ) (ht : Reference.Smooth t)
    (hs : tsupport t ⊆ G.projection '' ball z 1) :
    (∫ w in ball z 1, pairing G A u (lift t ht) (G.projection w)) =
      ∫ w in ball z 1, d (G.projection w) * t (G.projection w) :=
  (energy_eq_iff_disk G A hG z le_rfl u d hd t ht hs).mp (hweak _)

end Bolza.KYBall.NativeDiskWeak

#print axioms Bolza.KYBall.NativeDiskWeak.weak_on_disk
#print axioms Bolza.KYBall.NativeDiskWeak.energy_eq_iff_disk
