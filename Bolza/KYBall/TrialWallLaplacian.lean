/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialWallFlux
import Bolza.ThinPartConformalLaplacian

/-! The sign and density in the weak Laplacian formula for a straightened trial wall. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialWallLaplacian

open MeasureTheory Set
open scoped ContDiff
open ThinPartWeightedDivergence (Plane divergence directional)
open ThinPartConformalLaplacian (flatLaplacian)

/-- Euclidean gradient in the two real coordinates of the conformal chart. -/
def gradient (f : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1))

private theorem gradient_contDiffAt {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (gradient f) p := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  exact (hd.clm_apply contDiffAt_const).prodMk (hd.clm_apply contDiffAt_const)

/-- In a conformal chart the energy integrand is the Euclidean contraction.
The scalar load uses the chart's area density. It suffices to identify
the loaded Laplacian almost everywhere on each of the two rectangles. -/
theorem weak_across_wall {a m b c d : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d)
    (f g η q F₁ F₂ : Plane → ℝ) (hη : ContDiff ℝ 1 η)
    (hf : ∀ p ∈ Icc ((a, c) : Plane) (m, d), ContDiffAt ℝ 2 f p)
    (hg : ∀ p ∈ Icc ((m, c) : Plane) (b, d), ContDiffAt ℝ 2 g p)
    (hLeft : ∀ y, η (a, y) = 0) (hRight : ∀ y, η (b, y) = 0)
    (hBottom : ∀ x, η (x, c) = 0) (hTop : ∀ x, η (x, d) = 0)
    (hWall : ∀ y ∈ Icc c d, fderiv ℝ f (m, y) (1, 0) = fderiv ℝ g (m, y) (1, 0))
    (hLoad₁ : ∀ᵐ p ∂volume.restrict (Icc ((a, c) : Plane) (m, d)),
      flatLaplacian f p = q p * F₁ p)
    (hLoad₂ : ∀ᵐ p ∂volume.restrict (Icc ((m, c) : Plane) (b, d)),
      flatLaplacian g p = q p * F₂ p) :
    (∫ p in Icc ((a, c) : Plane) (m, d),
      directional η (gradient f) p - q p * (η p * F₁ p)) +
    (∫ p in Icc ((m, c) : Plane) (b, d),
      directional η (gradient g) p - q p * (η p * F₂ p)) = 0 := by
  have hIBP := TrialWallFlux.integral_by_parts_across_wall ham hmb hcd
    (gradient f) (gradient g) η hη
    (fun p hp => gradient_contDiffAt (hf p hp))
    (fun p hp => gradient_contDiffAt (hg p hp))
    hLeft hRight hBottom hTop hWall
  have hDiv (v : Plane → ℝ) (p : Plane) :
      divergence (gradient v) p = -flatLaplacian v p := by
    simp only [divergence, gradient, flatLaplacian, neg_neg]
  calc
    _ = (∫ p in Icc ((a, c) : Plane) (m, d),
          η p * divergence (gradient f) p + directional η (gradient f) p) +
        (∫ p in Icc ((m, c) : Plane) (b, d),
          η p * divergence (gradient g) p + directional η (gradient g) p) := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [hLoad₁] with p hp
        rw [hDiv, hp]
        ring
      · apply integral_congr_ae
        filter_upwards [hLoad₂] with p hp
        rw [hDiv, hp]
        ring
    _ = 0 := hIBP

end Bolza.KYBall.TrialWallLaplacian

#print axioms Bolza.KYBall.TrialWallLaplacian.weak_across_wall
