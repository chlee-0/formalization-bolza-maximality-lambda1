/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceSmooth
public import Bolza.LocalMaximalitySourceRayleigh
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceSelectedGradient
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (A : ThinPartAmbientL2.Cover Γ h)
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
/-- The actual selected weak gradient equals the smooth source gradient almost everywhere. -/
theorem smooth_gradient_ae (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (u : H)
    (hu : ∀ᵐ p ∂μ,sv u p=g p) :
    ThinPartSourceH1.gradient Γ h pr e ep sm hg A u =ᵐ[μ]
      ThinPartSourceSmooth.gradient Γ h e g := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let U := ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
  let E := ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
  let w := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha A (g ∘ e)
    (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm g hs)
    (ThinPartSourceSmooth.pull_compact Γ h e g)
  have hval : sv u=ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs := by
    apply Lp.ext
    filter_upwards [hu,ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs] with p hp hq
    exact hp.trans hq.symm
  have he : E u=w := by
    apply Subtype.ext
    change ThinPartAmbientScalarH1.value A ha (E u)=
      ThinPartAmbientSmoothScalar.smoothValue Γ h ha (g ∘ e)
        (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm g hs)
        (ThinPartSourceSmooth.pull_compact Γ h e g)
    rw [ThinPartSourceOperator.value_pull,hval]
    exact U.apply_symm_apply _
  have haeg := ThinPartAmbientSmoothScalar.smoothH1_gradient Γ h ha A (g ∘ e)
    (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm g hs)
    (ThinPartSourceSmooth.pull_compact Γ h e g)
  have hp := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae haeg
  filter_upwards [hp] with p hp
  change ThinPartSourceTests.pushforward Γ h e
    (ThinPartAmbientScalarH1.gradient A ha (E u)) p =
      ThinPartSourceTests.pushforward Γ h e
        (ThinPartAmbientSmoothScalar.smoothGradient Γ h (g ∘ e)) p
  rw [he]
  dsimp only [w]
  simp only [ThinPartSourceTests.pushforward,VectorField.mpullback,hp]
end Bolza.LocalMaximalitySourceSelectedGradient

run_cmd do
  let n := ``Bolza.LocalMaximalitySourceSelectedGradient.smooth_gradient_ae
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
