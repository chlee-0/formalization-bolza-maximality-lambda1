/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.ChartDistance
public import Bolza.ThinBalancedCut.TrialLipschitz
public import Bolza.ThinBalancedCut.Mass
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.TrialChartEnergy

open Filter Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.Distance ThinBalancedCut.TrialLipschitz ThinBalancedCut.ChartDistance
open ThinPartFermi
open scoped ENNReal NNReal ContDiff Manifold

/-- The global Fermi lift of the distance to an actual cut. -/
def distanceInCoordinates {X : Surface} (c : BalancedCut X) : Plane → ℝ :=
  (cutDistance c ∘ X.projection) ∘ lift 1

/-- The literal scalar trial pulled through the scale-one Fermi lift. -/
def trialInCoordinates {X : Surface} (c : BalancedCut X) (b : Bool) (W : ℝ) : Plane → ℝ :=
  (sideTrial c b W ∘ X.projection) ∘ lift 1

theorem distance_lipschitzOn_ball {X : Surface} (c : BalancedCut X) (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (distanceInCoordinates c) (Metric.ball 0 r) := by
  obtain ⟨K, hK⟩ := lift_lipschitzOn_ball r hr
  exact ⟨1 * K, (cutDistance_lift_lipschitz c).comp_lipschitzOnWith hK⟩

theorem trial_lipschitzOn_ball {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (trialInCoordinates c b W) (Metric.ball 0 r) := by
  obtain ⟨K, hK⟩ := lift_lipschitzOn_ball r hr
  exact ⟨_, (sideTrial_lift_lipschitz c b W hW).comp_lipschitzOnWith hK⟩

private theorem trial_nonneg {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (p : Plane) : 0 ≤ trialInCoordinates c b W p := by
  classical
  by_cases hp : X.projection (lift 1 p) ∈ c.side b
  · simp only [trialInCoordinates, Function.comp_apply, sideTrial, if_pos hp]
    have hd := (cutDistance_pos c b hp).le
    have hden : 0 < 2 * W := by positivity
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg Real.pi_pos.le (le_min hd hW.le)) hden.le
    · apply (div_le_iff₀ hden).mpr
      have hn := mul_le_mul_of_nonneg_left (min_le_right (cutDistance c (X.projection (lift 1 p))) W)
        Real.pi_pos.le
      nlinarith [mul_nonneg Real.pi_pos.le hW.le]
  · simp [trialInCoordinates, sideTrial, hp]

/-- Off the side, the zero value of the nonnegative trial forces its derivative to vanish. -/
theorem trial_fderiv_zero_off_side {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (p : Plane) (hp : X.projection (lift 1 p) ∉ c.side b) :
    fderiv ℝ (trialInCoordinates c b W) p = 0 := by
  classical
  have hz : trialInCoordinates c b W p = 0 := by simp [trialInCoordinates, sideTrial, hp]
  have hmin : IsMinOn (trialInCoordinates c b W) univ p :=
    isMinOn_univ_iff.mpr fun q => by
      rw [hz]
      exact trial_nonneg c b W hW q
  exact (hmin.isLocalMin univ_mem).fderiv_eq_zero

private theorem trial_fderiv_zero_saturated {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (p : Plane) (hp : X.projection (lift 1 p) ∈ c.side b)
    (hd : W ≤ distanceInCoordinates c p) :
    fderiv ℝ (trialInCoordinates c b W) p = 0 := by
  classical
  have harg : Real.pi * W / (2 * W) = Real.pi / 2 := by field_simp [hW.ne'] <;> ring
  have hs : trialInCoordinates c b W p = 1 := by
    change sideTrial c b W (X.projection (lift 1 p)) = 1
    rw [sideTrial, if_pos hp]
    change Real.sin (Real.pi * min (distanceInCoordinates c p) W / (2 * W)) = 1
    rw [min_eq_right hd, harg, Real.sin_pi_div_two]
  have hmax : IsMaxOn (trialInCoordinates c b W) univ p := by
    apply isMaxOn_univ_iff.mpr
    intro q
    rw [hs]
    by_cases hq : X.projection (lift 1 q) ∈ c.side b
    · simp only [trialInCoordinates, Function.comp_apply, sideTrial, if_pos hq]
      exact Real.sin_le_one _
    · simp [trialInCoordinates, sideTrial, hq]
  exact (hmax.isLocalMax univ_mem).fderiv_eq_zero

private theorem trial_fderiv_active {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (p : Plane) (hp : X.projection (lift 1 p) ∈ c.side b)
    (hr : distanceInCoordinates c p < W) (hd : DifferentiableAt ℝ (distanceInCoordinates c) p)
    (v : Plane) :
    fderiv ℝ (trialInCoordinates c b W) p v =
      (Real.pi / (2 * W) * Real.cos (Real.pi * distanceInCoordinates c p / (2 * W))) *
        fderiv ℝ (distanceInCoordinates c) p v := by
  classical
  let k := Real.pi / (2 * W)
  let d := distanceInCoordinates c
  have ha : HasDerivAt (fun r : ℝ => Real.sin (k * r)) (Real.cos (k * d p) * k) (d p) :=
    by simpa only [id_eq, mul_one] using ((hasDerivAt_id (d p)).const_mul k).sin
  have hder := ha.comp_hasFDerivAt p hd.hasFDerivAt
  have hside : ∀ᶠ q in 𝓝 p, X.projection (lift 1 q) ∈ c.side b :=
    (X.localDiffeo.contMDiff.continuous.comp (lift_continuous 1)).continuousAt.eventually
      ((c.openSide b).mem_nhds hp)
  have he : trialInCoordinates c b W =ᶠ[𝓝 p] (fun q => Real.sin (k * d q)) := by
    filter_upwards [hside, hd.continuousAt.eventually (Iio_mem_nhds hr)] with q hq hw
    change sideTrial c b W (X.projection (lift 1 q)) = _
    rw [sideTrial, if_pos hq]
    change Real.sin (Real.pi * min (distanceInCoordinates c q) W / (2 * W)) = Real.sin (k * d q)
    rw [min_eq_left hw.le]
    exact congrArg Real.sin (show Real.pi * d q / (2 * W) = k * d q
      from (div_mul_eq_mul_div _ _ _).symm)
  have hF := (hder.congr_of_eventuallyEq he).fderiv
  rw [hF]
  change (Real.cos (k * d p) * k) * (fderiv ℝ d p v) = _
  rw [show k * d p = Real.pi * d p / (2 * W) from div_mul_eq_mul_div _ _ _]
  ring

theorem energyDensity_nonneg {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (x : X.carrier) : 0 ≤ ThinBalancedCut.Mass.sideEnergyDensity c b W x := by
  classical
  by_cases hx : x ∈ c.side b
  · rw [ThinBalancedCut.Mass.sideEnergyDensity, indicator_of_mem hx]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  · simp [ThinBalancedCut.Mass.sideEnergyDensity, indicator_of_notMem hx]

/-- The squared differential applied to a Fermi tangent is bounded by the
literal energy density times the installed squared length of that tangent. -/
theorem trial_fderiv_sq_le {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (p v : Plane)
    (hd : DifferentiableAt ℝ (distanceInCoordinates c) p) :
    (fderiv ℝ (trialInCoordinates c b W) p v) ^ 2 ≤
      ThinBalancedCut.Mass.sideEnergyDensity c b W (X.projection (lift 1 p)) *
        ThinPartCollarCylinder.metric 1 p.1 v v := by
  classical
  have hm : 0 ≤ ThinPartCollarCylinder.metric 1 p.1 v v := by
    unfold ThinPartCollarCylinder.metric
    rw [mul_assoc]
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
  have hnonneg := mul_nonneg (energyDensity_nonneg c b W (X.projection (lift 1 p))) hm
  by_cases hp : X.projection (lift 1 p) ∈ c.side b
  · by_cases hr : distanceInCoordinates c p < W
    · have hb := abs_fderiv_lift_le (cutDistance c ∘ X.projection)
        (cutDistance_lift_lipschitz c) p v hd
      have hb₂ := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hb
      rw [sq_abs, Real.sq_sqrt hm] at hb₂
      have hmem : cutDistance c (X.projection (lift 1 p)) ∈ Ioc 0 W :=
        ⟨cutDistance_pos c b hp, hr.le⟩
      rw [trial_fderiv_active c b W p hp hr hd v,
        ThinBalancedCut.Mass.sideEnergyDensity, indicator_of_mem hp,
        ThinBalancedCut.Mass.deficitWeight, indicator_of_mem hmem,
        ENNReal.toReal_ofReal (sq_nonneg _)]
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_left hb₂ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · simpa [trial_fderiv_zero_saturated c b W hW p hp (le_of_not_gt hr)] using hnonneg
  · simpa [trial_fderiv_zero_off_side c b W hW p hp] using hnonneg

end Bolza.ThinBalancedCut.TrialChartEnergy
