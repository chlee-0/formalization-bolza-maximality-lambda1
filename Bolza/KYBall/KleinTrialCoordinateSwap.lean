/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialLaplacian
import Bolza.KYBall.KleinOctagonMirrors

/-! The Klein Laplacian in the axis order used by the marked octagon. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialCoordinateSwap

open Filter
open scoped ContDiff Topology UpperHalfPlane
open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)
open KleinTrialLaplacian (euler laplacian laplacian_eq)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d project)

/-- Exchange the two native Klein coordinates for the octagon's axis order. -/
def swap : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem octagon_coordinates (z : ℍ) :
    KleinOctagonMirrors.coordinates z = swap (project z) := rfl

private theorem swap_defect (p : Plane) : d (swap p) = d p := by
  change 1 - p.2 * p.2 - p.1 * p.1 = 1 - p.1 * p.1 - p.2 * p.2
  ring

private theorem derivative_swap {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (swap p)) (v : Plane) :
    fderiv ℝ (f ∘ swap) p v = fderiv ℝ f (swap p) (swap v) := by
  rw [(hf.hasFDerivAt.comp p swap.hasFDerivAt).fderiv]
  rfl

private theorem euler_swap {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (swap p)) :
    euler (f ∘ swap) =ᶠ[𝓝 p] (euler f ∘ swap) := by
  filter_upwards [swap.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with z hz
  exact derivative_swap (hz.differentiableAt (by norm_num)) z

private theorem euler_second_swap {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (swap p)) :
    euler (euler (f ∘ swap)) p = euler (euler f) (swap p) := by
  have h₁ : ContDiffAt ℝ 1 (euler f) (swap p) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_id
  change fderiv ℝ (euler (f ∘ swap)) p p = fderiv ℝ (euler f) (swap p) (swap p)
  rw [(euler_swap hf).fderiv_eq]
  exact derivative_swap (h₁.differentiableAt one_ne_zero) p

private theorem flat_swap {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f (swap p)) :
    flatLaplacian (f ∘ swap) p = flatLaplacian f (swap p) := by
  let dx : Plane → ℝ := fun z => fderiv ℝ f z (1, 0)
  let dy : Plane → ℝ := fun z => fderiv ℝ f z (0, 1)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) (swap p) := hf.fderiv_right (by norm_num)
  have hx : ContDiffAt ℝ 1 dx (swap p) := hD.clm_apply contDiffAt_const
  have hy : ContDiffAt ℝ 1 dy (swap p) := hD.clm_apply contDiffAt_const
  have hx' : (fun z => fderiv ℝ (f ∘ swap) z (1, 0)) =ᶠ[𝓝 p] dy ∘ swap := by
    filter_upwards [swap.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with z hz
    exact derivative_swap (hz.differentiableAt (by norm_num)) (1, 0)
  have hy' : (fun z => fderiv ℝ (f ∘ swap) z (0, 1)) =ᶠ[𝓝 p] dx ∘ swap := by
    filter_upwards [swap.continuous.continuousAt.eventually (hf.eventually (by norm_num))] with z hz
    exact derivative_swap (hz.differentiableAt (by norm_num)) (0, 1)
  unfold flatLaplacian
  rw [hx'.fderiv_eq, hy'.fderiv_eq, derivative_swap (hy.differentiableAt one_ne_zero),
    derivative_swap (hx.differentiableAt one_ne_zero)]
  change -(fderiv ℝ dy (swap p) (0, 1) + fderiv ℝ dx (swap p) (1, 0)) =
    -(fderiv ℝ dx (swap p) (1, 0) + fderiv ℝ dy (swap p) (0, 1))
  rw [add_comm]

/-- The Klein Laplacian transports from the native axis order to the
marked octagon order for any locally twice differentiable scalar. -/
theorem laplacian_swap {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f (swap p)) :
    laplacian (f ∘ swap) p = laplacian f (swap p) := by
  have hp' : 0 < d (swap p) := by simpa only [swap_defect] using hp
  rw [laplacian_eq hp (hf.comp p swap.contDiff.contDiffAt), laplacian_eq hp' hf,
    euler_second_swap hf, flat_swap hf, swap_defect p]
  rw [show euler (f ∘ swap) p = euler f (swap p) from
    derivative_swap (hf.differentiableAt (by norm_num)) p]

end Bolza.KYBall.KleinTrialCoordinateSwap

#print axioms Bolza.KYBall.KleinTrialCoordinateSwap.octagon_coordinates
#print axioms Bolza.KYBall.KleinTrialCoordinateSwap.laplacian_swap
