/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialLaplacian

/-! The product rule for the nonnegative Klein metric Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialProduct

open Filter
open scoped ContDiff Topology
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (divergence directional weightedDivergence linear_components)
open TrialWallFlux (divergence_test_smul)
open TrialWallLaplacian (gradient)
open KleinTrialLaplacian (euler inverseMetricGradient laplacian divergence_germ)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

private theorem inverse_gradient_mul {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    inverseMetricGradient (f * g) p =
      f p • inverseMetricGradient g p + g p • inverseMetricGradient f p := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) p = _ at h
  apply Prod.ext <;>
    simp only [inverseMetricGradient, gradient, euler, h,
      IsAddApply.add_apply, IsSMulApply.smul_apply,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

private theorem gradient_contDiffAt {f : Plane → ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (inverseMetricGradient f) p := by
  have hd : ContDiff ℝ 1 d :=
    (contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub (contDiff_snd.mul contDiff_snd)
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 1 (gradient f) p :=
    (hdf.clm_apply contDiffAt_const).prodMk (hdf.clm_apply contDiffAt_const)
  have hE : ContDiffAt ℝ 1 (euler f) p := hdf.clm_apply contDiffAt_id
  exact hd.contDiffAt.smul (hG.sub (hE.smul contDiffAt_id))

private theorem area_contDiffAt {p : Plane} (hp : 0 < d p) : ContDiffAt ℝ 1 areaDensity p := by
  have hd : ContDiffAt ℝ 1 d p :=
    ((contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub
      (contDiff_snd.mul contDiff_snd)).contDiffAt
  exact contDiffAt_const.div (hd.mul (hd.sqrt hp.ne'))
    (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')

private theorem divergence_add {V W : Plane → Plane} {p : Plane}
    (hV : ContDiffAt ℝ 1 V p) (hW : ContDiffAt ℝ 1 W p) :
    divergence (V + W) p = divergence V p + divergence W p := by
  have h₁ := ((hV.fst.differentiableAt one_ne_zero).hasFDerivAt.add
    (hW.fst.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have h₂ := ((hV.snd.differentiableAt one_ne_zero).hasFDerivAt.add
    (hW.snd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  change fderiv ℝ ((fun z => (V z).1) + fun z => (W z).1) p (1, 0) +
    fderiv ℝ ((fun z => (V z).2) + fun z => (W z).2) p (0, 1) = _
  simp only [h₁, h₂, IsAddApply.add_apply, divergence]
  ring

/-- The inverse metric pairs scalar differentials symmetrically. -/
theorem differential_symm (f g : Plane → ℝ) (p : Plane) :
    fderiv ℝ f p (inverseMetricGradient g p) =
      fderiv ℝ g p (inverseMetricGradient f p) := by
  rw [linear_components (fderiv ℝ f p) (inverseMetricGradient g p),
    linear_components (fderiv ℝ g p) (inverseMetricGradient f p)]
  simp only [inverseMetricGradient, gradient, euler, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [linear_components (fderiv ℝ f p) p, linear_components (fderiv ℝ g p) p]
  ring

/-- Multiplication adds the negative twice-mixed-gradient term for the
nonnegative Laplacian. -/
theorem laplacian_mul {f g : Plane → ℝ} {p : Plane} (hp : 0 < d p)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    laplacian (f * g) p =
      f p * laplacian g p + g p * laplacian f p -
        2 * fderiv ℝ f p (inverseMetricGradient g p) := by
  let V : Plane → Plane := fun z => areaDensity z • inverseMetricGradient g z
  let W : Plane → Plane := fun z => areaDensity z • inverseMetricGradient f z
  have hV : ContDiffAt ℝ 1 V p := (area_contDiffAt hp).smul (gradient_contDiffAt hg)
  have hW : ContDiffAt ℝ 1 W p := (area_contDiffAt hp).smul (gradient_contDiffAt hf)
  have hfg : (fun z => areaDensity z • inverseMetricGradient (f * g) z) =ᶠ[𝓝 p]
      ((fun z => f z • V z) + (fun z => g z • W z)) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with z hz hz'
    rw [inverse_gradient_mul (hz.differentiableAt (by norm_num))
      (hz'.differentiableAt (by norm_num))]
    simp only [Pi.add_apply, V, W, smul_add, smul_smul]
    rw [mul_comm (areaDensity z) (f z), mul_comm (areaDensity z) (g z)]
  have hf₁ : ContDiffAt ℝ 1 f p := hf.of_le (by norm_num)
  have hg₁ : ContDiffAt ℝ 1 g p := hg.of_le (by norm_num)
  have hFV : ContDiffAt ℝ 1 (fun z => f z • V z) p := hf₁.smul hV
  have hGW : ContDiffAt ℝ 1 (fun z => g z • W z) p := hg₁.smul hW
  unfold laplacian weightedDivergence
  rw [divergence_germ hfg, divergence_add hFV hGW,
    divergence_test_smul hf₁ hV, divergence_test_smul hg₁ hW]
  change -((f p * divergence V p + fderiv ℝ f p (areaDensity p • inverseMetricGradient g p) +
    (g p * divergence W p + fderiv ℝ g p (areaDensity p • inverseMetricGradient f p))) /
      areaDensity p) = _
  simp only [map_smul, smul_eq_mul, differential_symm g f p]
  have hρ : areaDensity p ≠ 0 :=
    one_div_ne_zero (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne')
  change _ = f p * -(divergence V p / areaDensity p) +
    g p * -(divergence W p / areaDensity p) - 2 * fderiv ℝ f p (inverseMetricGradient g p)
  field_simp [hρ] <;> ring

end Bolza.KYBall.KleinTrialProduct

#print axioms Bolza.KYBall.KleinTrialProduct.differential_symm
#print axioms Bolza.KYBall.KleinTrialProduct.laplacian_mul
