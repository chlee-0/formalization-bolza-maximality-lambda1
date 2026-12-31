/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.ChartDistance
public import Bolza.ThinBalancedCut.ChartWeakIdentity
public import Bolza.ThinPartAmbientChartTests

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.LipschitzNativeH1.ChartFlux

open MeasureTheory Metric Set Topology
open ThinPartFermi ThinBalancedCut.ChartDistance ThinBalancedCut.ChartWeakIdentity
open ThinPartWeightedDivergence (divergence weightedDivergence weighted_integral)
open scoped NNReal UpperHalfPlane

private theorem compact_support_in_ball (Y : Plane → Plane) (hc : HasCompactSupport Y) :
    ∃ r > (0 : ℝ), tsupport Y ⊆ ball 0 r := by
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport Y) from hc).exists_bound_of_continuousOn
    (f := fun p : Plane => p) continuous_id.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro p hp
  rw [mem_ball, dist_zero_right]
  exact (hB p hp).trans_lt (by linarith [le_max_left B (0 : ℝ)])

/-- Multiplying the test field by the Fermi density gives weighted integration by parts. -/
theorem weighted_flux {f : ℍ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (Y : Plane → Plane) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    (∫ p, (f ∘ lift 1) p * weightedDivergence (fun q => Real.cosh q.1) Y p
      ∂ThinPartAmbientVolume.coordinateVolume) =
      -(∫ p, fderiv ℝ (f ∘ lift 1) p (Y p) ∂ThinPartAmbientVolume.coordinateVolume) := by
  let ρ : Plane → ℝ := fun p => Real.cosh p.1
  let Z : Plane → Plane := fun p => ρ p • Y p
  let g := f ∘ lift 1
  have hρ : ContDiff ℝ 1 ρ := by fun_prop
  have hZ : ContDiff ℝ 1 Z := hρ.smul hY
  have hZc : HasCompactSupport Z := by
    change HasCompactSupport (ρ • Y)
    exact hc.smul_left
  obtain ⟨r, hr, hs⟩ := compact_support_in_ball Z hZc
  obtain ⟨C, hC⟩ := lift_lipschitzOn_ball r hr
  have hg : LipschitzOnWith (K * C) g (ball 0 r) := hf.comp_lipschitzOnWith hC
  rw [ThinPartAmbientChartTests.coordinateVolume_weighted,
    weighted_integral ρ hρ.continuous (fun p => (Real.cosh_pos p.1).le),
    weighted_integral ρ hρ.continuous (fun p => (Real.cosh_pos p.1).le)]
  have hleft (p : Plane) : ρ p * (g p * weightedDivergence ρ Y p) =
      g p * divergence Z p := by
    unfold weightedDivergence
    change ρ p * (g p * (divergence Z p / ρ p)) = _
    have hρne : ρ p ≠ 0 := (Real.cosh_pos p.1).ne'
    calc
      _ = g p * (divergence Z p * ρ p / ρ p) := by
        rw [mul_left_comm (ρ p), ← mul_div_assoc, mul_comm (ρ p) (divergence Z p)]
      _ = _ := by rw [mul_div_cancel_right₀ _ hρne]
  have hright (p : Plane) : ρ p * fderiv ℝ g p (Y p) = fderiv ℝ g p (Z p) := by
    change _ = fderiv ℝ g p (ρ p • Y p)
    rw [map_smul, smul_eq_mul]
  change (∫ p, ρ p * (g p * weightedDivergence ρ Y p)) =
    -(∫ p, ρ p * fderiv ℝ g p (Y p))
  simp_rw [hleft, hright]
  exact compact_flux g hg Z hZ hZc hs

end Bolza.LipschitzNativeH1.ChartFlux
