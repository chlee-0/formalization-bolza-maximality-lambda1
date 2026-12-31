/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceLiftSymmetry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartMotion

open scoped UpperHalfPlane Manifold ContDiff Bundle InnerProductSpace
open Filter Bundle
open ThinPartFermi ThinPartSourceLiftSymmetry

local notation "P" => 𝓘(ℝ, Plane)

private theorem fermiMap_differentiable (a : ℍ ≃ᵢ ℍ) : Differentiable ℝ (fermiMap a) := by
  have h : ContMDiff P P ω (fermiMap a) :=
    fermiDiffeomorph.contMDiff_invFun.comp
      ((ThinPartIsometryAnalytic.isometry_analytic a).comp fermiDiffeomorph.contMDiff_toFun)
  exact (contMDiff_iff_contDiff.mp h).differentiable (by simp)

private theorem fermiMap_inverse (a : ℍ ≃ᵢ ℍ) (p : Plane) :
    fermiMap a.symm (fermiMap a p) = p :=
  (fermiMap a).symm_apply_apply p

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem fermiMap_tangent_surjective (a : ℍ ≃ᵢ ℍ) (p : Plane) :
    Function.Surjective (fderiv ℝ (fermiMap a) p) := by
  let q := fermiMap a p
  have hp : fermiMap a.symm q = p := fermiMap_inverse a p
  have hd := fderiv_comp q (fermiMap_differentiable a (fermiMap a.symm q))
    (fermiMap_differentiable a.symm q)
  rw [show (fermiMap a : Plane → Plane) ∘ fermiMap a.symm = id from
    funext (fermiMap_inverse a.symm), fderiv_id, hp] at hd
  intro v
  exact ⟨fderiv ℝ (fermiMap a.symm) q v, (congrArg (fun L : Plane →L[ℝ] Plane => L v) hd).symm⟩

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem derivative_comp_motion (a : ℍ ≃ᵢ ℍ) (g : Plane → ℝ) (p v : Plane) :
    fderiv ℝ (g ∘ fermiMap a) p v =
      fderiv ℝ g (fermiMap a p) (fderiv ℝ (fermiMap a) p v) := by
  by_cases h : DifferentiableAt ℝ g (fermiMap a p)
  · exact congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      (fderiv_comp p h (fermiMap_differentiable a p))
  · have hn : ¬ DifferentiableAt ℝ (g ∘ fermiMap a) p := by
      intro hd
      have hc := (show DifferentiableAt ℝ (g ∘ fermiMap a)
          (fermiMap a.symm (fermiMap a p)) by rwa [fermiMap_inverse]).comp
        (fermiMap a p) (fermiMap_differentiable a.symm (fermiMap a p))
      have he : (g ∘ fermiMap a) ∘ fermiMap a.symm = g :=
        funext (fun q => congrArg g (fermiMap_inverse a.symm q))
      rw [he] at hc
      exact h hc
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hn]
    rfl

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- The actual hyperbolic motion preserves the Fermi metric in ordinary
Fréchet coordinates. -/
theorem fermiMap_metric (a : ℍ ≃ᵢ ℍ) (p u v : Plane) :
    ThinPartCollarCylinder.metric 1 (fermiMap a p).1
      (fderiv ℝ (fermiMap a) p u) (fderiv ℝ (fermiMap a) p v) =
    ThinPartCollarCylinder.metric 1 p.1 u v := by
  have h := fermi_metric a p u v
  rw [ThinPartFermiCurvature.installed_inner, ThinPartFermiCurvature.installed_inner,
    mfderiv_eq_fderiv] at h
  exact h

end Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.Integrals.ChartMotion
