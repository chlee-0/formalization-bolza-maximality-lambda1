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
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceSmoothOperator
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
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "H" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "sv" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
/-- Any full-H1 lift of the actual smooth scalar is the genuine smooth strong-domain H1 lift. -/
theorem lift_unique (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (u : H)
    (hu : ∀ᵐ y ∂μ,sv u y=g y) :
    ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
      (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)=u := by
  apply Subtype.ext
  apply Lp.ext
  have he : (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
      (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)).val=
      ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs :=
    ThinPartSourceOperator.h1Lift_value Γ h pr e ep sm hg A _
  rw [he]
  filter_upwards [ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs,hu] with y hy hv
  exact hy.trans hv.symm

variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
/-- The actual installed connection-trace Laplacian is an integrable load for every full-H1 test. -/
theorem smooth_weak_integral (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (v : H) :
    Integrable (fun y => ThinPartSourceSmooth.laplacian Γ h e g y*sv v y) μ ∧
    LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A
      (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
        (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)) v =
      ∫ y,ThinPartSourceSmooth.laplacian Γ h e g y*sv v y ∂μ := by
  let t := ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs
  have hL := ThinPartSourceSmooth.laplace_ae Γ h pr e ep sm hg A g hs
  have hi := (Lp.memLp (T t)).integrable_mul (Lp.memLp (sv v))
  refine ⟨hi.congr ?_,?_⟩
  · filter_upwards [hL] with y hy
    change (T (ThinPartSourceSmooth.element Γ h pr e ep sm hg A g hs)) y * sv v y = _
    rw [hy]
  · rw [LocalMaximalitySourceRayleigh.energy_apply,
      ThinPartSourceOperator.laplace_weak,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL] with y hy
    simp [RCLike.inner_apply,hy,mul_comm]
end Bolza.LocalMaximalitySourceSmoothOperator
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceSmoothOperator.lift_unique,
      ``Bolza.LocalMaximalitySourceSmoothOperator.smooth_weak_integral] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
