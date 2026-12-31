/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialLaplacian

/-! Weak integration across a straight wall in the Klein disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialWall

open MeasureTheory Set
open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (divergence directional weightedDivergence)
open TrialWallLaplacian (gradient)
open KleinTrialLaplacian (euler inverseMetricGradient laplacian)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

/-- The metric gradient flux in plane Lebesgue coordinates. -/
def flux (f : Plane → ℝ) (p : Plane) : Plane :=
  areaDensity p • inverseMetricGradient f p

private theorem flux_smooth {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (flux f) p := by
  have hD : ContDiffAt ℝ 1 d p :=
    ((contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub
      (contDiff_snd.mul contDiff_snd)).contDiffAt
  have hρ : ContDiffAt ℝ 1 areaDensity p :=
    contDiffAt_const.div (hD.mul (hD.sqrt hp.ne'))
      (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 1 (gradient f) p :=
    (hdf.clm_apply contDiffAt_const).prodMk (hdf.clm_apply contDiffAt_const)
  have hE : ContDiffAt ℝ 1 (euler f) p := hdf.clm_apply contDiffAt_id
  exact hρ.smul (hD.smul (hG.sub (hE.smul contDiffAt_id)))

private theorem div_flux {f : Plane → ℝ} {p : Plane} (hp : 0 < d p) :
    divergence (flux f) p = -areaDensity p * laplacian f p := by
  have hn : areaDensity p ≠ 0 :=
    one_div_ne_zero (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')
  unfold laplacian weightedDivergence
  change divergence (flux f) p = -areaDensity p * -(divergence (flux f) p / areaDensity p)
  field_simp [hn] <;> ring

/-- Matching branch differentials cancel the normal flux at a Klein wall.
The volume factor is the actual Klein area density. -/
theorem weak_across_wall {a m b c h : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hch : c ≤ h)
    (f g η : Plane → ℝ) (hη : ContDiff ℝ 1 η)
    (hd₁ : ∀ p ∈ Icc ((a, c) : Plane) (m, h), 0 < d p)
    (hd₂ : ∀ p ∈ Icc ((m, c) : Plane) (b, h), 0 < d p)
    (hf : ∀ p ∈ Icc ((a, c) : Plane) (m, h), ContDiffAt ℝ 2 f p)
    (hg : ∀ p ∈ Icc ((m, c) : Plane) (b, h), ContDiffAt ℝ 2 g p)
    (hLeft : ∀ y, η (a, y) = 0) (hRight : ∀ y, η (b, y) = 0)
    (hBottom : ∀ x, η (x, c) = 0) (hTop : ∀ x, η (x, h) = 0)
    (hWall : ∀ y ∈ Icc c h, fderiv ℝ f (m, y) = fderiv ℝ g (m, y)) :
    (∫ p in Icc ((a, c) : Plane) (m, h), directional η (flux f) p -
      areaDensity p * (η p * laplacian f p)) +
    (∫ p in Icc ((m, c) : Plane) (b, h), directional η (flux g) p -
      areaDensity p * (η p * laplacian g p)) = 0 := by
  have hIBP := TrialWallFlux.integral_by_parts_across_wall ham hmb hch
    (flux f) (flux g) η hη
    (fun p hp => flux_smooth (hd₁ p hp) (hf p hp))
    (fun p hp => flux_smooth (hd₂ p hp) (hg p hp)) hLeft hRight hBottom hTop
    (fun y hy => by simp only [flux, inverseMetricGradient, gradient, euler, hWall y hy])
  calc
    _ = (∫ p in Icc ((a, c) : Plane) (m, h),
          η p * divergence (flux f) p + directional η (flux f) p) +
        (∫ p in Icc ((m, c) : Plane) (b, h),
          η p * divergence (flux g) p + directional η (flux g) p) := by
      congr 1
      · apply setIntegral_congr_fun measurableSet_Icc
        intro p hp
        change directional η (flux f) p - areaDensity p * (η p * laplacian f p) =
          η p * divergence (flux f) p + directional η (flux f) p
        rw [div_flux (hd₁ p hp)]
        ring
      · apply setIntegral_congr_fun measurableSet_Icc
        intro p hp
        change directional η (flux g) p - areaDensity p * (η p * laplacian g p) =
          η p * divergence (flux g) p + directional η (flux g) p
        rw [div_flux (hd₂ p hp)]
        ring
    _ = 0 := hIBP

end Bolza.KYBall.KleinTrialWall

#print axioms Bolza.KYBall.KleinTrialWall.weak_across_wall
