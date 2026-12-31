/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceSmoothDensity
public import Bolza.LocalMaximalityModelMetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityModelGram
open Topology Filter Set Bundle
open scoped Manifold ContDiff
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
section Model
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
variable [gC : RiemannianBundle (fun p : M => TangentSpace C p)]
omit gC in
/-- The actual identity-model derivative converts inverse-chart coordinate vectors. -/
theorem derivative (f : ℂ → M) (z : ℂ) (hf : ContMDiffAt C C ω f z) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    LocalMaximalityModelMetric.tangentEquiv (f z) (mfderiv C P f z v) =
      mfderiv C C f z v := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hreal : ContMDiffAt C P ω f z :=
    ThinPartRealModel.identity_to_real.contMDiffAt.comp z hf
  have hd : (LocalMaximalityModelMetric.tangentEquiv (f z)).toContinuousLinearMap.comp
      (mfderiv C P f z) = mfderiv C C f z := by
    rw [LocalMaximalityModelMetric.tangentEquiv_coe]
    exact (mfderiv_comp z
      (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp))
      (hreal.mdifferentiableAt (by simp))).symm
  exact congrArg (fun L => L v) hd

end Model
section Gram
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThinPartFermi.Plane M] [IsManifold P ω M]
variable [RiemannianBundle (fun p : M => TangentSpace P p)]
variable [IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane (fun p : M => TangentSpace P p)]
/-- Smooth coordinate Gram entries for an analytic parametrization into the
installed analytic real metric, on an open domain. -/
theorem gram_smooth (f : ℂ → M) (U : Set ℂ) (hU : IsOpen U)
    (hf : ContMDiffOn C P ω f U) (v w : ℂ) :
    ContDiffOn ℝ ∞ (fun z => inner ℝ (mfderiv C P f z v) (mfderiv C P f z w)) U := by
  have hs (a : ℂ) : ContMDiff C (C).tangent ∞
      (fun z : ℂ => (⟨z,a⟩ : TangentBundle C ℂ)) := by
    intro z
    rw [contMDiffAt_section_iff]
    simpa only [trivializationAt_model_space_apply] using
      (contMDiff_const : ContMDiff C C ∞ (fun _ : ℂ => a)) z
  intro z hz
  have hfz := (hf z hz).contMDiffAt (hU.mem_nhds hz)
  have hv (a : ℂ) : ContMDiffAt C (P).tangent ∞
      (fun y : ℂ => (⟨f y,mfderiv C P f y a⟩ : TangentBundle P M)) z :=
    (hfz.contMDiffAt_tangentMap (X := (⟨z,a⟩ : TangentBundle C ℂ)) (by simp)).comp z (hs a z)
  have H : ContDiffAt ℝ ∞ (fun y => inner ℝ (mfderiv C P f y v) (mfderiv C P f y w)) z :=
    ((hv v).inner_bundle (hv w)).contDiffAt
  exact H.contDiffWithinAt
end Gram
end Bolza.LocalMaximalityModelGram
run_cmd do
  for n in [``Bolza.LocalMaximalityModelGram.derivative, ``Bolza.LocalMaximalityModelGram.gram_smooth] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
