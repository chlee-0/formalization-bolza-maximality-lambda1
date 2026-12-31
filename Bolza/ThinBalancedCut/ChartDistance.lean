/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartHyperbolicDistance
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.ChartDistance

open Filter Metric Set Topology
open ThinPartFermi ThinPartFermiCovering ThinPartHyperbolicDistance ThinPartFermiPaths
open scoped ContDiff Manifold NNReal UpperHalfPlane

/-- The scale-one inverse Fermi map is Lipschitz on each bounded coordinate ball. -/
theorem lift_lipschitzOn_ball (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (lift 1) (ball 0 r) := by
  let Z : Plane → ℂ := fun p => (lift 1 p : ℂ)
  have hZ : ContDiff ℝ 1 Z :=
    contMDiff_iff_contDiff.mp ((coe_analytic.comp (lift_analytic 1)).of_le (by simp))
  have hK := isCompact_closedBall (0 : Plane) r
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hZ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨q, _hq, hq⟩ := hK.exists_isMinOn
    ⟨0, mem_closedBall_self hr.le⟩
    (UpperHalfPlane.continuous_im.comp (lift_continuous 1)).continuousOn
  let a := (lift 1 q).im
  have ha : 0 < a := (lift 1 q).im_pos
  let C : ℝ≥0 := ⟨|D|, abs_nonneg _⟩
  have hb : LipschitzOnWith C Z (ball 0 r) := by
    apply (convex_ball (0 : Plane) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro p _
      exact hZ.differentiable (by simp) p
    · intro p hp
      change ‖fderiv ℝ Z p‖ ≤ |D|
      exact (hD p (ball_subset_closedBall hp)).trans (le_abs_self _)
  let K : ℝ≥0 := ⟨(C : ℝ) / a, div_nonneg C.2 ha.le⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun p hp u hu => ?_⟩
  have hab : a ≤ Real.sqrt ((lift 1 p).im * (lift 1 u).im) := by
    rw [← Real.sqrt_mul_self ha.le]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (hq (ball_subset_closedBall hp)) (hq (ball_subset_closedBall hu))
      ha.le (lift 1 p).im_pos.le
  calc
    dist (lift 1 p) (lift 1 u) ≤ dist (Z p) (Z u) / Real.sqrt ((lift 1 p).im * (lift 1 u).im) :=
      UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _
    _ ≤ dist (Z p) (Z u) / a := div_le_div_of_nonneg_left dist_nonneg ha hab
    _ ≤ (K : ℝ) * dist p u := by
      change _ ≤ ((C : ℝ) / a) * dist p u
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hb.dist_le_mul p hp u hu) ha.le

/-- A unit native Lipschitz constant bounds the coordinate derivative by the Fermi norm. -/
theorem abs_fderiv_lift_le (f : ℍ → ℝ) (hf : LipschitzWith 1 f) (p v : Plane)
    (hd : DifferentiableAt ℝ (f ∘ lift 1) p) :
    |fderiv ℝ (f ∘ lift 1) p v| ≤
      Real.sqrt (ThinPartCollarCylinder.metric 1 p.1 v v) := by
  let G : ℝ → ℍ := fun t => lift 1 (p + t • v)
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 G :=
    have hl : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) 1 (lift 1) :=
      (lift_analytic 1).of_le (by simp)
    hl.comp
      ((contDiff_const.add (contDiff_id.smul contDiff_const) :
        ContDiff ℝ 1 (fun t : ℝ => p + t • v)).contMDiff)
  have hline : HasLineDerivAt ℝ (f ∘ lift 1) (fderiv ℝ (f ∘ lift 1) p v) p v :=
    hd.hasFDerivAt.hasLineDerivAt v
  have hleft : Tendsto (fun t : ℝ => |slope (f ∘ G) 0 t|) (𝓝[>] 0)
      (𝓝 |fderiv ℝ (f ∘ lift 1) p v|) := by
    simpa only [G, Function.comp_def, slope_def_module, sub_zero, zero_smul, add_zero,
      smul_eq_mul] using hline.tendsto_slope_zero_right.abs
  have hright := norm_slope_limit G hG 0
  have hspeed : speed G 0 = Real.sqrt (ThinPartCollarCylinder.metric 1 p.1 v v) := by
    rw [← hyperbolicSpeed_eq_speed G hG]
    have hpath : fermiPath 0 p v = G := by
      funext t
      change (0 : ℝ) +ᵥ lift 1 (p + t • v) = lift 1 (p + t • v)
      exact zero_vadd ℝ _
    simpa only [hpath, zero_smul, add_zero] using fermiPath_speed 0 p v 0
  rw [← hspeed]
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have hbound : |f (G t) - f (G 0)| ≤ dist (G 0) (G t) := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm (G t) (G 0)] using
      hf.dist_le_mul (G t) (G 0)
  have hdist := UpperHalfPlane.dist_le_dist_coe_div_sqrt (G 0) (G t)
  rw [slope_def_field, sub_zero, abs_div, abs_of_pos htpos, slope_def_module, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htpos]
  rw [dist_eq_norm, norm_sub_rev] at hdist
  change |f (G t) - f (G 0)| / t ≤
    (t⁻¹ * ‖(G t : ℂ) - (G 0 : ℂ)‖) / Real.sqrt ((G 0).im * (G t).im)
  rw [div_eq_inv_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbound.trans hdist) (inv_nonneg.mpr htpos.le)

end Bolza.ThinBalancedCut.ChartDistance
