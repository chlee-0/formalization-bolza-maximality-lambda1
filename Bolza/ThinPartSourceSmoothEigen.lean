/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module


public import Bolza.ThinPartSourceSmooth

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceSmooth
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
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg

variable (A : ThinPartAmbientL2.Cover Γ h)
local notation "T" => ThinPartSourceOperator.laplace Γ h pr e ep sm hg A
variable [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

include h ep sm hg in
/-- A smooth pointwise solution gives a native weak eigenvector, including zero. -/
theorem value_mem_eigenspace (g : M → ℝ) (hs : ContMDiff P IR ∞ g) (t : ℝ)
    (he : ∀ y, laplacian Γ h e g y = t * g y) :
    value Γ h pr e ep sm hg g hs ∈
      ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A t := by
  let x := element Γ h pr e ep sm hg A g hs
  apply (ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A t _).mpr
  refine ⟨x.property, ?_⟩
  change T x = t • (x : Lp ℝ 2 μ)
  apply Lp.ext
  filter_upwards [laplace_ae Γ h pr e ep sm hg A g hs,
    value_ae Γ h pr e ep sm hg g hs, Lp.coeFn_smul t (x : Lp ℝ 2 μ)] with y hl hv hm
  exact hl.trans ((he y).trans ((congrArg (t * ·) hv.symm).trans hm.symm))

end Bolza.ThinPartSourceSmooth

#print axioms Bolza.ThinPartSourceSmooth.value_mem_eigenspace
