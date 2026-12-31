/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LipschitzNativeH1.Projection
public import Bolza.LipschitzNativeH1.ChartFlux
public import Bolza.ThinBalancedCut.ChartTestAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LipschitzNativeH1.NativeWeakIdentity

open Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle NNReal InnerProductSpace
open PaperSkeleton.Model
open LipschitzNativeH1.Projection
open ThinBalancedCut.GradientDescent ThinBalancedCut.ChartTestAssembly
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence

variable {X : Surface}
local notation "P" => 𝓘(ℝ, Plane)
local notation "Γ" => X.group
local notation "h" => X.disjoint
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "A" => Ambient Γ
local notation "μ" => ThinPartAmbientVolume.metricVolume Γ h
local notation "Test" => ThinPartAmbientWeakTests.TestField Γ h ha

/-- Weighted compact tests in the Fermi chart give the full native weak identity. -/
theorem weak_identity (F : X.carrier → ℝ) {K : ℝ≥0}
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) (hu : u =ᵐ[μ] F ∘ X.quotient)
    (hE :
      letI := chartedSpace Γ h
      letI := analytic_manifold Γ h ha
      letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
      Integrable (fun q => @norm (TangentSpace P q) _ (nativeGradient F q) ^ 2) μ) :
    ThinPartSourceH1.NativeIdentity Γ h u (nativeGradient F) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let C := ThinPartAmbientL2.canonicalCover Γ h
  let V := nativeGradient F
  let f := F ∘ X.quotient
  have hV := gradient_measurable Γ h ha f
  let s := ThinPartAmbientWeakGraph.stateOfField C ha u V hV hE
  have hI (Y : Test) : Integrable (fun q => u q * divergence Γ h Y.field q) μ :=
    (Lp.memLp u).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha Y)
  have hAE (Y : Test) : (fun q => u q * divergence Γ h Y.field q) =ᵐ[μ]
      (fun q => f q * divergence Γ h Y.field q) := by
    filter_upwards [hu] with q hq
    rw [hq]
  have hJ (Y : Test) :
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (Y.field q)) μ := by
    apply (ThinPartAmbientWeakGraph.pairing_integrable C ha s Y).congr
    filter_upwards [ThinPartAmbientWeakGraph.stateOfField_gradient C ha u V hV hE] with q hq
    rw [hq]
  have hfI (Y : Test) : Integrable (fun q => f q * divergence Γ h Y.field q) μ :=
    (hI Y).congr (hAE Y)
  intro Y
  refine ⟨hI Y, hJ Y, (integral_congr_ae (hAE Y)).trans ?_⟩
  apply all_test_identities Γ h ha f V hfI hJ _ Y
  intro z Z hs
  apply chart_test_identity Γ h ha f z Z hs (hfI Z).aestronglyMeasurable (hJ Z).aestronglyMeasurable
  rw [show f ∘ projection Γ = (F ∘ X.projection) ∘ lift 1 from fermi_pullback F]
  exact ChartFlux.weighted_flux (pullback_lipschitz hF)

end Bolza.LipschitzNativeH1.NativeWeakIdentity
