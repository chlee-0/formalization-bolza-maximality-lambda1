/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.ChartWeakIdentity
public import Bolza.ThinBalancedCut.TrialChartEnergy
public import Bolza.ThinPartAmbientChartTests

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.TrialChartGradient

open Filter MeasureTheory Metric Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinPartFermi
open ThinPartWeightedDivergence (divergence weightedArea weightedDivergence weighted_integral)
open ThinBalancedCut.ChartWeakIdentity ThinBalancedCut.TrialChartEnergy
open scoped NNReal

private theorem diagonal_nonneg (p u : Plane) :
    0 ≤ ThinPartCollarCylinder.metric 1 p.1 u u := by
  unfold ThinPartCollarCylinder.metric
  rw [mul_assoc]
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

/-- The actual coordinate gradient vanishes off the side, including points over the cut. -/
theorem chart_gradient_zero_off_side {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (p : Plane) (hp : X.projection (lift 1 p) ∉ c.side b) :
    ThinPartAmbientSmoothScalar.planarGradient (trialInCoordinates c b W) p = 0 := by
  simp [ThinPartAmbientSmoothScalar.planarGradient, trial_fderiv_zero_off_side c b W hW p hp]

/-- Rademacher and the directional estimate bound the exact Fermi squared gradient
almost everywhere, for the actual chart density. -/
theorem chart_gradient_energy_ae {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) :
    ∀ᵐ p ∂ThinPartAmbientVolume.coordinateVolume,
      ThinPartCollarCylinder.metric 1 p.1
          (ThinPartAmbientSmoothScalar.planarGradient (trialInCoordinates c b W) p)
          (ThinPartAmbientSmoothScalar.planarGradient (trialInCoordinates c b W) p) ≤
        ThinBalancedCut.Mass.sideEnergyDensity c b W (X.projection (lift 1 p)) := by
  rw [ThinPartAmbientChartTests.coordinateVolume_weighted, weightedArea]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hdiff := ae_differentiableAt_of_ball_lipschitz (distanceInCoordinates c)
    (distance_lipschitzOn_ball c)
  filter_upwards [hdiff] with p hp
  let F := trialInCoordinates c b W
  let V := ThinPartAmbientSmoothScalar.planarGradient F p
  let e := ThinPartCollarCylinder.metric 1 p.1 V V
  have he : 0 ≤ e := diagonal_nonneg p V
  by_cases he' : 0 < e
  · have hb := trial_fderiv_sq_le c b W hW p V hp
    change (fderiv ℝ F p V) ^ 2 ≤ _ * e at hb
    rw [← ThinPartAmbientSmoothScalar.planarGradient_pair F p V] at hb
    change e ^ 2 ≤ _ * e at hb
    change e ≤ _
    exact (mul_le_mul_iff_of_pos_right he').mp (by simpa only [pow_two] using hb)
  · have he0 : e = 0 := le_antisymm (le_of_not_gt he') he
    change e ≤ _
    rw [he0]
    exact energyDensity_nonneg c b W _

private theorem compact_support_in_ball (Y : Plane → Plane) (hc : HasCompactSupport Y) :
    ∃ r > (0 : ℝ), tsupport Y ⊆ ball 0 r := by
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport Y) from hc).exists_bound_of_continuousOn
    (f := fun p : Plane => p) continuous_id.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro p hp
  rw [mem_ball, dist_zero_right]
  exact (hB p hp).trans_lt (by linarith [le_max_left B (0 : ℝ)])

/-- Compact C1 tests of the literal trial satisfy weighted weak integration by parts
in scale-one Fermi coordinates. -/
theorem trial_weighted_flux {X : Surface} (c : BalancedCut X) (b : Bool)
    (W : ℝ) (hW : 0 < W) (Y : Plane → Plane) (hY : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) :
    (∫ p, trialInCoordinates c b W p * weightedDivergence (fun q => Real.cosh q.1) Y p
        ∂ThinPartAmbientVolume.coordinateVolume) =
      -(∫ p, fderiv ℝ (trialInCoordinates c b W) p (Y p)
        ∂ThinPartAmbientVolume.coordinateVolume) := by
  let ρ : Plane → ℝ := fun p => Real.cosh p.1
  let Z : Plane → Plane := fun p => ρ p • Y p
  let f := trialInCoordinates c b W
  have hρ : ContDiff ℝ 1 ρ := by fun_prop
  have hZ : ContDiff ℝ 1 Z := hρ.smul hY
  have hZc : HasCompactSupport Z := by
    change HasCompactSupport (ρ • Y)
    exact hc.smul_left
  obtain ⟨r, hr, hs⟩ := compact_support_in_ball Z hZc
  obtain ⟨K, hK⟩ := trial_lipschitzOn_ball c b W hW r hr
  rw [ThinPartAmbientChartTests.coordinateVolume_weighted,
    weighted_integral ρ hρ.continuous (fun p => (Real.cosh_pos p.1).le),
    weighted_integral ρ hρ.continuous (fun p => (Real.cosh_pos p.1).le)]
  have hleft (p : Plane) : ρ p * (f p * weightedDivergence ρ Y p) =
      f p * divergence Z p := by
    unfold weightedDivergence
    change ρ p * (f p * (divergence Z p / ρ p)) = _
    have hρne : ρ p ≠ 0 := (Real.cosh_pos p.1).ne'
    calc
      _ = f p * (divergence Z p * ρ p / ρ p) := by
        rw [mul_left_comm (ρ p), ← mul_div_assoc, mul_comm (ρ p) (divergence Z p)]
      _ = _ := by rw [mul_div_cancel_right₀ _ hρne]
  have hright (p : Plane) : ρ p * fderiv ℝ f p (Y p) = fderiv ℝ f p (Z p) := by
    change _ = fderiv ℝ f p (ρ p • Y p)
    rw [map_smul, smul_eq_mul]
  change (∫ p, ρ p * (f p * weightedDivergence ρ Y p)) =
    -(∫ p, ρ p * fderiv ℝ f p (Y p))
  simp_rw [hleft, hright]
  exact compact_flux f hK Z hZ hZc hs

end Bolza.ThinBalancedCut.TrialChartGradient
