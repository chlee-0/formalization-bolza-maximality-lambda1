/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FormData
import Bolza.KYBall.Statement
import Bolza.KYBall.Reference
import Bolza.NativeEnergyExpansion

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Surface

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped Manifold ContDiff ENNReal

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

abbrev localMu (G : Geometry) (x y : Fin 3 → ℝ) :=
  T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y)

def w (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) : ℝ :=
  ‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2

/-- The coefficient Cν is the existing inverse-metric coefficient. Its
`BeltramiTensor.tensor` is the negative of KY's L. -/
abbrev coefficient (G : Geometry) (x y : Fin 3 → ℝ) (p : Space) :=
  InverseMetric.actual (localMu G x y) MeasurableFrame.canonicalCover p

def density (m : MemberCover G x y hS hs) : Space → ℝ :=
  LocalMaximalityCurveVolume.areaRatio (localMu G x y) MeasurableFrame.canonicalCover m.phi

def d (m : MemberCover G x y hS hs) (p : Space) : ℝ := density m p - 1

abbrev metric (m : MemberCover G x y hS hs) :=
  LocalMaximalityCurveMetric.bundle (g0 := G.metric) (localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover m.phi
    (T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1

def volume (m : MemberCover G x y hS hs) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume (metric m) m.Γh m.hh m.eh

theorem volume_eq_withDensity (m : MemberCover G x y hS hs) :
    volume m = (BolzaSpectralInput.nativeVolume G).withDensity
      (fun p => ENNReal.ofReal (density m p)) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  exact LocalMaximalityCurveDensityTransport.source_volume_scale (localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi (T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1
    G.projection m.prh G.localDiffeo m.smh G.pullback m.hgh G.group m.Γh G.disjoint m.hh
    G.quotient m.eh G.projection_eq m.eph

/-- KY's Gauss--Bonnet normalization for the actual member volume. -/
def MemberArea (m : MemberCover G x y hS hs) : Prop :=
  (∫ p, density m p ∂BolzaSpectralInput.nativeVolume G) = 4 * Real.pi

def energyDensity (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) (p : Space) : ℝ := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceH1.scalarNormedGroup G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  letI := ThinPartSourceH1.scalarNormedSpace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg A
  exact NativeEnergyExpansion.kraw G A x y u v p

def energyIntegral (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (x y : Fin 3 → ℝ) (u v : Reference.H1 G A) : ℝ :=
  ∫ p, energyDensity (x := x) (y := y) A u v p ∂BolzaSpectralInput.nativeVolume G

def massIntegral (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (u v : Reference.H1 G A) : ℝ :=
  ∫ p, density m p * (Reference.value G A u p * Reference.value G A v p)
    ∂BolzaSpectralInput.nativeVolume G

def curvatureLoad (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (v : Reference.H1 G A) : ℝ :=
  ∫ p, -d m p * Reference.value G A v p ∂BolzaSpectralInput.nativeVolume G

theorem massIntegral_one (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) :
    massIntegral A m (Reference.one G A) (Reference.one G A) =
      ∫ p, density m p ∂BolzaSpectralInput.nativeVolume G := by
  unfold massIntegral
  apply integral_congr_ae
  filter_upwards [Reference.one_ae G A] with p hp
  simp only [hp, mul_one]

theorem curvatureLoad_eq (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (v : Reference.H1 G A) :
    curvatureLoad A m v =
      ∫ p, (1 - density m p) * Reference.value G A v p ∂BolzaSpectralInput.nativeVolume G := by
  unfold curvatureLoad
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change -d m p * Reference.value G A v p = (1 - density m p) * Reference.value G A v p
    rw [d, neg_sub]

def variationalBound (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) (mass Q : Reference.Bilin G A) : Prop :=
  ∀ u : Reference.H1 G A,
    memberLambda m * SchurMass.form mass (Reference.one G A) u u ≤ Q u u

/-- K1 on one member. Each readout uses the same member and reference cover. -/
abbrev Forms (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (m : MemberCover G x y hS hs) :=
  FormData.Forms (Reference.H1 G A) (energyIntegral A x y) (massIntegral A m)
    (Reference.one G A) (∫ p, density m p ∂BolzaSpectralInput.nativeVolume G)
    (∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, 1 - w G x y p ≤ density m p)
    (∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, density m p ≤ (1 - Statement.k G x y ^ 2)⁻¹)
    (fun u => (Reference.value G A u : Space → ℝ) =ᵐ[BolzaSpectralInput.nativeVolume G] m.phi)
    (curvatureLoad A m) (variationalBound A m)

theorem centered_entry_of_area {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    {m : MemberCover G x y hS hs} (forms : Forms A m) (ha : MemberArea m)
    (u v : Reference.H1 G A) :
    SchurMass.form forms.mass (Reference.one G A) u v =
      (∫ p, density m p * (Reference.value G A u p * Reference.value G A v p)
        ∂BolzaSpectralInput.nativeVolume G) -
      (∫ p, density m p * Reference.value G A u p ∂BolzaSpectralInput.nativeVolume G) *
      (∫ p, density m p * Reference.value G A v p ∂BolzaSpectralInput.nativeVolume G) /
        (4 * Real.pi) := by
  have hsym (a b : Reference.H1 G A) : forms.mass a b = forms.mass b a := by
    rw [forms.mass_eq a b, forms.mass_eq b a]
    unfold massIntegral
    exact integral_congr_ae (ae_of_all _ fun p =>
      congrArg (fun z : ℝ => density m p * z)
        (mul_comm (Reference.value G A a p) (Reference.value G A b p)))
  have htotal : forms.mass (Reference.one G A) (Reference.one G A) = 4 * Real.pi :=
    forms.total_eq.trans ha
  have hne : forms.mass (Reference.one G A) (Reference.one G A) ≠ 0 :=
    by rw [htotal]; positivity
  have hm (a : Reference.H1 G A) : forms.mass (Reference.one G A) a =
      ∫ p, density m p * Reference.value G A a p ∂BolzaSpectralInput.nativeVolume G := by
    rw [forms.mass_eq]
    unfold massIntegral
    apply integral_congr_ae
    filter_upwards [Reference.one_ae G A] with p hp
    simp only [hp, one_mul]
  rw [SchurMass.form_apply _ _ hsym hne, hm u, hm v, htotal, forms.mass_eq, massIntegral]

end Bolza.KYBall.Surface
