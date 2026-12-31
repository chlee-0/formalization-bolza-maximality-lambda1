/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Differential identities for the radial power in the octagon trial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinTrialWeight

open Filter
open scoped ContDiff Topology
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (divergence directional weightedDivergence)
open TrialWallFlux (divergence_test_smul)
open TrialWallLaplacian (gradient)
open KleinTrialLaplacian (euler inverseMetricGradient laplacian divergence_germ)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)

/-- The power of the Klein disk defect in the trial. -/
def weight (q : ℝ) (p : Plane) : ℝ := d p ^ q

private theorem defect_smooth (n : ℕ∞ω) : ContDiff ℝ n d :=
  (contDiff_const.sub (contDiff_fst.mul contDiff_fst)).sub (contDiff_snd.mul contDiff_snd)

theorem weight_smooth {p : Plane} (hp : 0 < d p) (q : ℝ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (weight q) p :=
  (defect_smooth n).contDiffAt.rpow_const_of_ne hp.ne'

private theorem weight_direction {p : Plane} (hp : 0 < d p) (q : ℝ) (v : Plane) :
    fderiv ℝ (weight q) p v = -2 * (q * weight (q - 1) p) * (p.1 * v.1 + p.2 * v.2) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hd := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub (hx.mul hx)).sub (hy.mul hy)
  have h := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hp.ne')).comp_hasFDerivAt p hd
  change HasFDerivAt (weight q) _ p at h
  rw [h.fderiv]
  simp only [IsSMulApply.smul_apply, IsSubApply.sub_apply,
    IsZeroApply.zero_apply, IsAddApply.add_apply, smul_eq_mul]
  change (q * weight (q - 1) p) *
    (0 - (p.1 * v.1 + p.1 * v.1) - (p.2 * v.2 + p.2 * v.2)) = _
  ring

private theorem mul_weight {p : Plane} (hp : 0 < d p) (q r : ℝ) :
    weight q p * weight r p = weight (q + r) p :=
  (Real.rpow_add hp q r).symm

private theorem weight_one (p : Plane) : weight 1 p = d p := Real.rpow_one _

/-- The inverse Klein metric applied to the radial power differential. -/
theorem inverse_gradient_weight {p : Plane} (hp : 0 < d p) (q : ℝ) :
    inverseMetricGradient (weight q) p = (-2 * q * weight (q + 1) p) • p := by
  have hshift : d p * (d p * weight (q - 1) p) = weight (q + 1) p := by
    rw [← weight_one p, mul_weight hp, mul_weight hp]
    congr 1
    ring
  rw [← hshift]
  apply Prod.ext <;>
    simp only [inverseMetricGradient, euler, gradient, weight_direction hp,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    unfold d <;> ring

private theorem flux_weight {p : Plane} (hp : 0 < d p) (q : ℝ) :
    areaDensity p • inverseMetricGradient (weight q) p =
      (-2 * q * weight (q - 1 / 2) p) • p := by
  have hhalf : Real.sqrt (d p) = weight (1 / 2) p := Real.sqrt_eq_rpow _
  have hsplit : weight (q + 1) p = d p * (Real.sqrt (d p) * weight (q - 1 / 2) p) := by
    rw [hhalf, ← weight_one p, mul_weight hp, mul_weight hp]
    congr 1
    ring
  rw [inverse_gradient_weight hp, smul_smul, hsplit, areaDensity]
  congr 1
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

/-- The radial term for the nonnegative Klein Laplacian. -/
theorem laplacian_weight {p : Plane} (hp : 0 < d p) (q : ℝ) :
    laplacian (weight q) p = weight q p * (2 * q * (1 - 2 * q) +
      2 * q * (2 * q + 1) * d p) := by
  let a : Plane → ℝ := fun z => -2 * q * weight (q - 1 / 2) z
  have hA : ContDiffAt ℝ 1 a p := contDiffAt_const.mul (weight_smooth hp _ _)
  have hflux : (fun z => areaDensity z • inverseMetricGradient (weight q) z) =ᶠ[𝓝 p]
      (fun z => a z • id z) := by
    filter_upwards [(defect_smooth 1).continuous.continuousAt.eventually
      (eventually_gt_nhds hp)] with z hz
    exact flux_weight hz q
  have hdiv : divergence (id : Plane → Plane) p = 2 := by
    change fderiv ℝ Prod.fst p (1, 0) + fderiv ℝ Prod.snd p (0, 1) = 2
    rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
    norm_num
  have ha : directional a id p =
      (-2 * q) * (-2 * ((q - 1 / 2) * weight ((q - 1 / 2) - 1) p) *
        (p.1 * p.1 + p.2 * p.2)) := by
    unfold directional a
    rw [fderiv_fun_mul (differentiableAt_const _)
      ((weight_smooth hp (q - 1 / 2) 1).differentiableAt one_ne_zero)]
    have hz : fderiv ℝ (fun _ : Plane => -2 * q) p = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (-2 * q) p).fderiv
    simp only [hz, smul_zero, add_zero, smul_apply, smul_eq_mul, id_eq, weight_direction hp]
  have hs (r : ℝ) : weight r p * (d p * Real.sqrt (d p)) = weight (r + (1 + 1 / 2)) p := by
    rw [Real.sqrt_eq_rpow]
    change weight r p * (d p * weight (1 / 2) p) = _
    rw [← weight_one p, mul_weight hp, mul_weight hp]
  have hs₁ : weight (q - 1 / 2) p * (d p * Real.sqrt (d p)) = d p * weight q p := by
    rw [hs, ← weight_one p, mul_weight hp]
    congr 1
    ring
  have hs₂ : weight (q - 1 / 2 - 1) p * (d p * Real.sqrt (d p)) = weight q p := by
    rw [hs]
    congr 1
    ring
  rw [laplacian, weightedDivergence, divergence_germ hflux,
    divergence_test_smul hA contDiffAt_id, hdiv, ha, areaDensity]
  dsimp only [a]
  simp only [one_div, div_inv_eq_mul]
  calc
    _ = 4 * q * (weight (q - 1 / 2) p * (d p * Real.sqrt (d p))) -
      4 * q * (q - 1 / 2) * (p.1 * p.1 + p.2 * p.2) *
        (weight (q - 1 / 2 - 1) p * (d p * Real.sqrt (d p))) := by ring
    _ = _ := by rw [hs₁, hs₂]; unfold d; ring

end Bolza.KYBall.KleinTrialWeight

#print axioms Bolza.KYBall.KleinTrialWeight.weight_smooth
#print axioms Bolza.KYBall.KleinTrialWeight.inverse_gradient_weight
#print axioms Bolza.KYBall.KleinTrialWeight.laplacian_weight
