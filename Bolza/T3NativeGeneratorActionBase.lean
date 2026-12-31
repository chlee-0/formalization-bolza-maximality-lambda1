/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaximalitySourceIsometryH1
public import Bolza.T3NativeWPGenerators

/-! The native generator pullbacks and their value, mass and energy laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.T3NativeGeneratorAction
open Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts GeneratorTransport

section Generic
local notation "Pg" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold Pg ω M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun y : M => TangentSpace Pg y)]
variable [IsContMDiffRiemannianBundle Pg 1 Plane (fun y : M => TangentSpace Pg y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) Pg ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace Pg (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) Pg pr z v) (mfderiv 𝓘(ℝ,ℂ) Pg pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "μg" => ThinPartSourceVolume.metricVolume Γ h e
local notation "Hg" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "svg" => ThinPartSourceH1.value Γ h pr e ep sm hg A

theorem value_smul (c : ℝ) (w : Hg) : svg (c • w) = c • svg w := rfl

/-- An a.e. scalar identity of values is an identity in the actual source H1. -/
theorem eq_smul_of_ae (u w : Hg) (c : ℝ)
    (hu : ((svg u : Lp ℝ 2 μg) : M → ℝ) =ᵐ[μg] fun p => c * (svg w : M → ℝ) p) :
    u = c • w := by
  have hval : svg u = svg (c • w) := by
    rw [value_smul Γ h pr e ep sm hg A c w]
    apply Lp.ext
    filter_upwards [hu, Lp.coeFn_smul c (svg w)] with p h1 h2
    rw [h1, h2]
    rfl
  apply Subtype.ext
  first
    | exact hval
    | simpa [ThinPartSourceH1.value] using hval

/-- A pullback value law turns an a.e. scalar law into a law of the linear map. -/
theorem law_of_ae (R : Hg →ₗ[ℝ] Hg) (φ : M → M)
    (hR : ∀ u, ((svg (R u) : Lp ℝ 2 μg) : M → ℝ) =ᵐ[μg] fun p => (svg u : M → ℝ) (φ p))
    (u w : Hg) (c : ℝ)
    (hlaw : (fun p => (svg u : M → ℝ) (φ p)) =ᵐ[μg] fun p => c * (svg w : M → ℝ) p) :
    R u = c • w :=
  eq_smul_of_ae Γ h pr e ep sm hg A (R u) w c ((hR u).trans hlaw)

/-- Conversely, a law of the linear map is an a.e. scalar law of the values. -/
theorem ae_of_law (R : Hg →ₗ[ℝ] Hg) (φ : M → M)
    (hR : ∀ u, ((svg (R u) : Lp ℝ 2 μg) : M → ℝ) =ᵐ[μg] fun p => (svg u : M → ℝ) (φ p))
    (u w : Hg) (c : ℝ) (hlaw : R u = c • w) :
    (fun p => (svg u : M → ℝ) (φ p)) =ᵐ[μg] fun p => c * (svg w : M → ℝ) p := by
  have h1 := hR u
  rw [hlaw, value_smul Γ h pr e ep sm hg A c w] at h1
  filter_upwards [h1, Lp.coeFn_smul c (svg w)] with p a b
  rw [← a, b]
  rfl

end Generic

section Native
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "one0" => LocalMaximalitySourceRayleigh.one G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A

/-- The real analytic diffeomorphism on the SAME point map of an actual generator,
obtained from its native hyperbolic lift. -/
def realGenerator (k : Generator) : Diffeomorph P P Space Space ω :=
  ThinPartHolomorphicSource.realDiffeomorph G.projection (T3NativeWPCover.covering G)
    (T3NativeWPCover.surjective G) (T3NativeWPCover.complex_localDiffeo G) G.localDiffeo
    (T3NativeWPGenerators.complexDiffeomorph k)

theorem realGenerator_apply (k : Generator) (p : Space) :
    realGenerator G k p = k.homeomorph p := rfl

/-- The H1 action of EVERY actual generator: pullback value law, D0n/M0n invariance and
surjectivity on the full actual H1 space. -/
theorem generator_action (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ R : H0 →ₗ[ℝ] H0,
      (∀ u, ((sv (R u) : Lp ℝ 2 μN) : Space → ℝ) =ᵐ[μN]
        fun p => (sv u : Space → ℝ) (k.homeomorph p)) ∧
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      Function.Surjective R := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  have hφ : ContMDiff P P ∞ (k.homeomorph : Space → Space) :=
    (realGenerator G k).contMDiff.of_le le_top
  have hφs : ContMDiff P P ∞ (k.homeomorph.symm : Space → Space) :=
    (realGenerator G k).symm.contMDiff.of_le le_top
  have hiso : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (k.homeomorph p)) _
        (mfderiv P P k.homeomorph p v) (mfderiv P P k.homeomorph p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPGenerators.metric G k p v w
  have hisos : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (k.homeomorph.symm p)) _
        (mfderiv P P k.homeomorph.symm p v) (mfderiv P P k.homeomorph.symm p w) =
        @inner ℝ (TangentSpace P p) _ v w := fun p v w =>
    T3NativeWPCover.metric G (T3NativeWPGenerators.complexDiffeomorph k).symm p v w
  have hmp : MeasurePreserving (k.homeomorph : Space → Space) μN μN :=
    ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (realGenerator G k) hiso
  have hmps : MeasurePreserving (k.homeomorph.symm : Space → Space) μN μN :=
    ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (realGenerator G k).symm hisos
  have hφss : ContMDiff P P ∞ (k.homeomorph.symm.symm : Space → Space) := by
    rw [Homeomorph.symm_symm]
    exact hφ
  refine ⟨LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso u]
    exact Lp.coeFn_compMeasurePreserving (sv u) hmp
  · exact LocalMaximalitySourceIsometryH1.action_energy G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_mass G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso
  · exact LocalMaximalitySourceIsometryH1.action_surjective G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A k.homeomorph hφ hφs hmp hiso
      k.homeomorph.symm hφs hφss hmps hisos (fun p => k.homeomorph.symm_apply_apply p)

end Native

end Bolza.T3NativeGeneratorAction
