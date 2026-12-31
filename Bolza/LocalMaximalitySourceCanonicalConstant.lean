/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceConstant
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceCanonicalConstant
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
theorem one_eq_constant :
    LocalMaximalitySourceRayleigh.one Γ h pr e ep sm hg A=
      ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
        (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (fun _ : M => (1 : ℝ)) contMDiff_const) := by
  let o := LocalMaximalitySourceRayleigh.one Γ h pr e ep sm hg A
  let ch := ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A
    (ThinPartSourceSmooth.element Γ h pr e ep sm hg A (fun _ : M => (1 : ℝ)) contMDiff_const)
  let mass := LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A
  have hc : ∀ᵐ p ∂μ,ch.val p=1 :=
    LocalMaximalitySourceConstant.constant_value Γ h pr e ep sm hg A 1
  have hp (v : H) : mass o v=mass ch v := by
    rw [LocalMaximalitySourceRayleigh.mass_one]
    change (∫ p,v.val p ∂μ)=inner ℝ ch.val v.val
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc] with p hcp
    simp [hcp,RCLike.inner_apply]
  have hz : mass (o-ch) (o-ch)=0 := by
    calc
      _ = mass o (o-ch)-mass ch (o-ch) :=
        congrArg (fun f : H →ₗ[ℝ] ℝ => f (o-ch)) (map_sub mass o ch)
      _ = 0 := by rw [hp (o-ch),sub_self]
  have hn : ‖(o-ch).val‖^2=0 := by
    rw [LocalMaximalitySourceRayleigh.mass_diag] at hz
    exact hz
  have hval : (o-ch).val=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (o-ch).val])
  have he : o-ch=0 := by
    apply Subtype.ext
    exact hval
  exact sub_eq_zero.mp he

theorem one_value : ∀ᵐ p ∂μ,(LocalMaximalitySourceRayleigh.one Γ h pr e ep sm hg A).val p=1 := by
  rw [one_eq_constant Γ h pr e ep sm hg A]
  exact LocalMaximalitySourceConstant.constant_value Γ h pr e ep sm hg A 1
end Bolza.LocalMaximalitySourceCanonicalConstant
run_cmd do
  for n in [``Bolza.LocalMaximalitySourceCanonicalConstant.one_eq_constant,
      ``Bolza.LocalMaximalitySourceCanonicalConstant.one_value] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
