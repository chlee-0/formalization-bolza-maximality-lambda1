/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityMetricPullback
public import Bolza.ThinPartRealModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityModelMetric
open Topology Set Bundle
open scoped Manifold ContDiff
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]

/-- The actual identity derivative across the two existing model structures. -/
def tangentEquiv (p : M) :
    letI := ThinPartRealModel.chartedSpace M
    TangentSpace P p ≃L[ℝ] TangentSpace C p := by
  letI := ThinPartRealModel.chartedSpace M
  exact (ThinPartRealModel.modelEquiv (M := M)).mfderivToContinuousLinearEquiv (by simp) p

theorem tangentEquiv_coe (p : M) :
    letI := ThinPartRealModel.chartedSpace M
    (tangentEquiv p).toContinuousLinearMap = mfderiv P C (fun x : M => x) p := by
  letI := ThinPartRealModel.chartedSpace M
  exact Diffeomorph.mfderivToContinuousLinearEquiv_coe _ (by simp)

/-- Literal scalar differentials satisfy the chain rule across the identity model map. -/
theorem differential (f : M → ℝ) (hf : MDifferentiable C 𝓘(ℝ,ℝ) f) (p : M) :
    letI := ThinPartRealModel.chartedSpace M
    mfderiv P 𝓘(ℝ,ℝ) f p =
      (mfderiv C 𝓘(ℝ,ℝ) f p).comp (tangentEquiv p).toContinuousLinearMap := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  rw [tangentEquiv_coe]
  exact mfderiv_comp p (hf p)
    (ThinPartRealModel.identity_to_complex.mdifferentiable (by simp) p)

variable [gC : RiemannianBundle (fun p : M => TangentSpace C p)]

@[instance_reducible]
def bundle :
    letI := ThinPartRealModel.chartedSpace M
    RiemannianBundle (fun p : M => TangentSpace P p) := by
  letI := ThinPartRealModel.chartedSpace M
  exact LocalMaximalityMetricPullback.bundle (fun p : M => tangentEquiv p)

theorem inner_eq (p : M) :
    letI := ThinPartRealModel.chartedSpace M
    ∀ v w : TangentSpace P p,
    letI := bundle (gC := gC)
    inner ℝ v w = gC.g.inner p (tangentEquiv p v) (tangentEquiv p w) := by
  letI := ThinPartRealModel.chartedSpace M
  intro v w
  rfl


theorem gradient_pair (f : M → ℝ) (hf : MDifferentiable C 𝓘(ℝ,ℝ) f) (p : M)
    (x : TangentSpace C p) (hx : ∀ w, gC.g.inner p x w = mfderiv C 𝓘(ℝ,ℝ) f p w) :
    letI := ThinPartRealModel.chartedSpace M
    ∀ v : TangentSpace P p,
    letI := bundle (gC := gC)
    inner ℝ ((tangentEquiv p).symm x) v = mfderiv P 𝓘(ℝ,ℝ) f p v := by
  letI := ThinPartRealModel.chartedSpace M
  intro v
  change gC.g.inner p (tangentEquiv p ((tangentEquiv p).symm x)) (tangentEquiv p v) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,hx,differential f hf p]
  rfl

theorem gradient_energy (p : M) (x y : TangentSpace C p) :
    letI := ThinPartRealModel.chartedSpace M
    letI := bundle (gC := gC)
    inner ℝ ((tangentEquiv p).symm x) ((tangentEquiv p).symm y) = gC.g.inner p x y := by
  letI := ThinPartRealModel.chartedSpace M
  change gC.g.inner p (tangentEquiv p ((tangentEquiv p).symm x))
    (tangentEquiv p ((tangentEquiv p).symm y)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
end Bolza.LocalMaximalityModelMetric
