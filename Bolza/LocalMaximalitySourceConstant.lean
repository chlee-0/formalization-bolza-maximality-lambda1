/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceSmoothOperator
public import Bolza.LocalMaximalitySourceRayleigh
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceConstant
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
variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
include ep sm hg in
theorem laplacian_const (c : ℝ) (p : M) :
    ThinPartSourceSmooth.laplacian Γ h e (fun _ : M => c) p=0 := by
  rw [ThinPartSourceSmooth.laplacian,ThinPartSourceSmooth.gradient_const Γ h pr e ep sm hg c]
  change -LinearMap.trace ℝ (TangentSpace P p) ((ThinPartConnectionTransport.connection M) 0 p).toLinearMap=0
  rw [CovariantDerivative.zero]
  simp
theorem constant_weak (c : ℝ) (v : H) :
    LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A
      (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
        (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (fun _ : M => c) contMDiff_const)) v=0 := by
  rw [(LocalMaximalitySourceSmoothOperator.smooth_weak_integral Γ h pr e ep sm hg A
    (fun _ : M => c) contMDiff_const v).2]
  simp_rw [laplacian_const Γ h pr e ep sm hg c]
  simp
theorem constant_value (c : ℝ) :
    ∀ᵐ p ∂μ,(ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
      (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (fun _ : M => c) contMDiff_const)).val p=c := by
  have he : (ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
      (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (fun _ : M => c) contMDiff_const)).val=
      ThinPartSourceSmooth.value Γ h pr e ep sm hg (fun _ : M => c) contMDiff_const :=
    ThinPartSourceOperator.h1Lift_value Γ h pr e ep sm hg A _
  rw [he]
  exact ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg (fun _ : M => c) contMDiff_const
end Bolza.LocalMaximalitySourceConstant
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceConstant.laplacian_const,
      ``Bolza.LocalMaximalitySourceConstant.constant_weak,
      ``Bolza.LocalMaximalitySourceConstant.constant_value] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
