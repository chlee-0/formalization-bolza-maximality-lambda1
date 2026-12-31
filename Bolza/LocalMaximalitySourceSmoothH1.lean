/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceSmooth
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceSmoothH1
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal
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
/-- Compact smooth source values enter the existing full H1 graph through its actual native equivalence.
No strong operator-domain membership is assumed or used. -/
theorem smooth_admission (g : M → ℝ) (hs : ContMDiff P IR ∞ g) :
    ∃ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
      ∀ᵐ y ∂ThinPartSourceVolume.metricVolume Γ h e,
        ThinPartSourceH1.value Γ h pr e ep sm hg A u y=g y := by
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  let v := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha A (g ∘ e)
    (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm g hs)
    (ThinPartSourceSmooth.pull_compact Γ h e g)
  let u := (ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A).symm v
  refine ⟨u,?_⟩
  change ∀ᵐ y ∂ThinPartSourceVolume.metricVolume Γ h e,
    ThinPartSourceSmooth.value Γ h pr e ep sm hg g hs y=g y
  exact ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg g hs
end Bolza.LocalMaximalitySourceSmoothH1
run_cmd do
  let name := ``Bolza.LocalMaximalitySourceSmoothH1.smooth_admission
  let info ← Lean.getConstInfo name
  if info.type.hasSorry then Lean.throwError m!"{name}: recovery in theorem type"
  match info with
  | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
  | _ => Lean.throwError m!"{name}: expected theorem"
