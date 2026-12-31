/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialWallLaplacian
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume

/-! The nonnegative Laplace expression in the Klein coordinates of the trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialLaplacian

open Filter Set
open scoped ContDiff Topology
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (divergence directional weightedDivergence linear_components)
open TrialWallLaplacian (gradient)
open TrialWallFlux (divergence_test_smul)
open ThinPartConformalLaplacian (flatLaplacian)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d lift coordinates pullback_metric)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

/-- The Euler field in the two Klein coordinates. -/
def euler (f : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ f p p

/-- The Klein inverse metric `d(I - ppᵀ)` applied to the coordinate differential. -/
def inverseMetricGradient (f : Plane → ℝ) (p : Plane) : Plane :=
  d p • (gradient f p - euler f p • p)

/-- The nonnegative divergence-form expression with native Klein density. -/
def laplacian (f : Plane → ℝ) (p : Plane) : ℝ :=
  -weightedDivergence areaDensity (inverseMetricGradient f) p

/-- The coordinate gradient pairs with every tangent direction under the
actual pulled-back hyperbolic metric to give the scalar differential. -/
theorem metric_gradient_pairing (f : Plane → ℝ) (p v : Plane) (hp : 0 < d p) :
    ThinPartFermi.upperMetric (lift p hp)
      (fderiv ℝ coordinates p (inverseMetricGradient f p)) (fderiv ℝ coordinates p v) =
      fderiv ℝ f p v := by
  rw [pullback_metric p _ v hp]
  simp only [inverseMetricGradient, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, gradient, euler]
  rw [linear_components (fderiv ℝ f p) p, linear_components (fderiv ℝ f p) v]
  field_simp [hp.ne'] <;> simp only [d] <;> ring

private def scale (p : Plane) : ℝ := (Real.sqrt (d p))⁻¹

private theorem d_smooth : ContDiff ℝ 1 d :=
  (contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub (contDiff_snd.mul contDiff_snd)

private theorem scale_smooth {p : Plane} (hp : 0 < d p) :
    ContDiffAt ℝ 1 scale p :=
  (d_smooth.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

private theorem scale_direction {p : Plane} (hp : 0 < d p) (v : Plane) :
    fderiv ℝ scale p v = scale p * (p.1 * v.1 + p.2 * v.2) / d p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub (hx.mul hx)).sub (hy.mul hy)
  have h := ((Real.hasDerivAt_sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').comp_hasFDerivAt p hd
  change HasFDerivAt scale _ p at h
  rw [h.fderiv]
  simp only [IsSMulApply.smul_apply, IsSubApply.sub_apply,
    IsZeroApply.zero_apply, IsAddApply.add_apply,
    smul_eq_mul, scale]
  change (-(1 / (2 * Real.sqrt (d p))) / (Real.sqrt (d p)) ^ 2) *
      (0 - (p.1 * v.1 + p.1 * v.1) - (p.2 * v.2 + p.2 * v.2)) =
    (Real.sqrt (d p))⁻¹ * (p.1 * v.1 + p.2 * v.2) / d p
  have hs := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hp.ne', hs]
  rw [Real.sq_sqrt hp.le]
  ring

theorem divergence_germ {V W : Plane → Plane} {p : Plane}
    (h : V =ᶠ[𝓝 p] W) : divergence V p = divergence W p := by
  have h₁ : (fun z => (V z).1) =ᶠ[𝓝 p] fun z => (W z).1 := h.mono
    fun _ hz => congrArg Prod.fst hz
  have h₂ : (fun z => (V z).2) =ᶠ[𝓝 p] fun z => (W z).2 := h.mono
    fun _ hz => congrArg Prod.snd hz
  simp only [divergence, h₁.fderiv_eq, h₂.fderiv_eq]

/-- The Klein metric expression equals the Euler-field formula used for
the octagon trial moments. The Euclidean Laplacian has the nonnegative sign. -/
theorem laplacian_eq {f : Plane → ℝ} {p : Plane} (hp : 0 < d p)
    (hf : ContDiffAt ℝ 2 f p) :
    laplacian f p = d p * (euler (euler f) p + euler f p + flatLaplacian f p) := by
  let radial : Plane → Plane := fun z => euler f z • z
  let B : Plane → Plane := gradient f - radial
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have hG : ContDiffAt ℝ 1 (gradient f) p :=
    (hdf.clm_apply contDiffAt_const).prodMk (hdf.clm_apply contDiffAt_const)
  have he : ContDiffAt ℝ 1 (euler f) p := hdf.clm_apply contDiffAt_id
  have hR : ContDiffAt ℝ 1 radial p := he.smul contDiffAt_id
  have hB : ContDiffAt ℝ 1 B p := hG.sub hR
  have hRad : divergence radial p = 2 * euler f p + euler (euler f) p := by
    rw [show radial = (fun z => euler f z • id z) from rfl,
      divergence_test_smul he contDiffAt_id]
    have hi : divergence (id : Plane → Plane) p = 2 := by
      change fderiv ℝ Prod.fst p (1, 0) + fderiv ℝ Prod.snd p (0, 1) = 2
      rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
      norm_num
    rw [hi]
    change euler f p * 2 + euler (euler f) p = _
    ring
  have hBdiv : divergence B p =
      -flatLaplacian f p - (2 * euler f p + euler (euler f) p) := by
    have hg₁ := hG.fst.differentiableAt one_ne_zero
    have hg₂ := hG.snd.differentiableAt one_ne_zero
    have hr₁ := hR.fst.differentiableAt one_ne_zero
    have hr₂ := hR.snd.differentiableAt one_ne_zero
    change fderiv ℝ ((fun z => (gradient f z).1) - (fun z => (radial z).1)) p (1, 0) +
      fderiv ℝ ((fun z => (gradient f z).2) - (fun z => (radial z).2)) p (0, 1) = _
    rw [(hg₁.hasFDerivAt.sub hr₁.hasFDerivAt).fderiv,
      (hg₂.hasFDerivAt.sub hr₂.hasFDerivAt).fderiv]
    rw [← hRad]
    simp only [divergence, flatLaplacian, gradient, neg_neg, IsSubApply.sub_apply]
    ring
  have hDot : p.1 * (B p).1 + p.2 * (B p).2 = d p * euler f p := by
    have hlin := linear_components (fderiv ℝ f p) p
    change p.1 * (gradient f p - euler f p • p).1 +
      p.2 * (gradient f p - euler f p • p).2 = d p * euler f p
    simp only [gradient, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, d, euler]
    rw [hlin]
    ring
  have hArea : ContinuousAt d p := d_smooth.continuous.continuousAt
  have hGerm : (fun z => areaDensity z • inverseMetricGradient f z) =ᶠ[𝓝 p]
      (fun z => scale z • B z) := by
    filter_upwards [hArea.eventually (eventually_gt_nhds hp)] with z hz
    have hz' : 0 < d z := hz
    change areaDensity z • (d z • B z) = _
    rw [smul_smul, areaDensity, scale]
    congr 1
    field_simp [hz'.ne', (Real.sqrt_pos.mpr hz').ne']
  rw [laplacian, weightedDivergence, divergence_germ hGerm,
    divergence_test_smul (scale_smooth hp) hB, hBdiv, directional,
    scale_direction hp, hDot]
  unfold areaDensity scale
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

end Bolza.KYBall.KleinTrialLaplacian

#print axioms Bolza.KYBall.KleinTrialLaplacian.laplacian_eq
#print axioms Bolza.KYBall.KleinTrialLaplacian.metric_gradient_pairing
