/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYCoarsePotential
import Bolza.KYBall.KYCoarseLocalChartBranches
import Bolza.KYBall.KYCoarsePowerDegrees
import Bolza.KYBall.KYSchwarzianDiskBranch
import Bolza.KYBall.KYCoarseInfinityPole
import Bolza.KYBall.KYSchwarzianRoot

/-! The order-eight reciprocal chart at the actual vertex gives the weighted
affine Schwarzian limit at infinity. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYCoarsePhysicalInfinity

open Filter Set Topology
open scoped UpperHalfPlane Manifold ContDiff
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2EOctagonBelyiSide.SphereComplex (finiteChart infinityChart infinityChart_source
  infinityChart_infty infinityChart_symm_apply)
open R2EOctagonBelyiSide.SphereReciprocal (reciprocal_coe)
open R2EOctagonBelyiSide.Vertex (vertex)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCayleySchwarz (fromDisk)
open KYCoarsePotential (ordinary potential potential_of_branch)
open KYRatioSchwarzian (schwarzian)
open KYSchwarzianMobius (mobius)
open private hasDerivAt_mobius analyticAt_mobius from Bolza.KYBall.KYSchwarzianMobius

set_option maxHeartbeats 500000 in
theorem at_infinity (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    Tendsto (fun w => w ^ 2 * potential N w) (cocompact ℂ) (𝓝 (63 / 128 : ℂ)) := by
  have hs : N.map (pTriangle vertex) ∈ infinityChart.source := by
    rw [N.vertex_infty, infinityChart_source]
    exact OnePoint.infty_ne_coe _
  have hAtlas : infinityChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.subset_maximalAtlas (by
      change infinityChart ∈ ({finiteChart, infinityChart} : Set _)
      simp)
  have hBranches := KYCoarseLocalChartBranches.exists_chart_branches G F vertex infinityChart hAtlas hs
  dsimp only at hBranches
  rw [N.vertex_infty, infinityChart_infty, KYCoarsePowerDegrees.vertex_degree] at hBranches
  obtain ⟨B, hB₀, hBa, hBd, hNear⟩ := hBranches
  let T (v : ℂ) := schwarzian B v + (63 / 128 : ℂ) * (deriv B v / B v) ^ 2
  have hT : Tendsto (fun v => v ^ 2 * T v) (𝓝[≠] (0 : ℂ)) (𝓝 (63 / 128 : ℂ)) := by
    simpa only [T, sub_zero] using
      KYSchwarzianRoot.tendsto_regular_pole (63 / 128) hBa hB₀ hBd
  apply KYCoarseInfinityPole.affine_limit hT
  have hInv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded
  have hOutside : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 ∧ w ≠ 1 := by
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
      (isCompact_singleton (x := (1 : ℂ))).compl_mem_cocompact] with w h₀ h₁
    exact ⟨h₀, h₁⟩
  have hInvWithin : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hInv, tendsto_principal.mpr (hOutside.mono fun w hw => inv_ne_zero hw.1)⟩
  filter_upwards [hInvWithin.eventually hNear, hOutside] with w hw hwo
  obtain ⟨g, hg₀, hDisk, hga, hgd, hPow, hProj⟩ := hw
  let L (v : ℂ) := fromDisk vertex (g v)
  obtain ⟨hLa, hLd, hLS⟩ := KYSchwarzianDiskBranch.fromDisk_branch vertex hga hgd hDisk
  change AnalyticAt ℂ (fun v => (L v : ℂ)) w⁻¹ at hLa
  change deriv (fun v => (L v : ℂ)) w⁻¹ ≠ 0 at hLd
  change schwarzian (fun v => (L v : ℂ)) w⁻¹ = schwarzian g w⁻¹ at hLS
  have hMob : mobius 0 1 1 0 = fun v : ℂ => v⁻¹ := by
    funext v
    simp [mobius, one_div]
  have hDen : (1 : ℂ) * w + 0 ≠ 0 := by simpa only [one_mul, add_zero] using hwo.1
  have hInvA : AnalyticAt ℂ (fun v : ℂ => v⁻¹) w := by
    rw [← hMob]
    exact analyticAt_mobius 0 1 1 0 w hDen
  have hInvD : HasDerivAt (fun v : ℂ => v⁻¹) (-(1 / w ^ 2)) w := by
    simpa only [hMob, zero_mul, one_mul, add_zero, zero_sub, neg_div] using
      hasDerivAt_mobius 0 1 1 0 w hDen
  have hAffine : (fun v => N.map (pTriangle (L v⁻¹))) =ᶠ[𝓝 w]
      (fun v => (v : OnePoint ℂ)) := by
    filter_upwards [hProj.comp_tendsto hInvA.continuousAt.tendsto,
      continuousAt_id.eventually_ne hwo.1] with v hv hne
    change N.map (pTriangle (L v⁻¹)) = infinityChart.symm v⁻¹ at hv
    have hv0 : v ≠ 0 := hne
    rw [hv, infinityChart_symm_apply, reciprocal_coe (inv_ne_zero hv0), one_div, inv_inv]
  have hLcomp : AnalyticAt ℂ (fun v => (L v⁻¹ : ℂ)) w := hLa.comp hInvA
  have hLcompD : deriv (fun v => (L v⁻¹ : ℂ)) w ≠ 0 := by
    change deriv ((fun v => (L v : ℂ)) ∘ fun v : ℂ => v⁻¹) w ≠ 0
    rw [(hLa.differentiableAt.hasDerivAt.comp w hInvD).deriv]
    exact mul_ne_zero hLd (neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero _ hwo.1)))
  have ho : w ∈ ordinary := by simpa [ordinary, branchValues, hwo.1, hwo.2, OnePoint.coe_ne_infty]
  have hEq : potential N w = schwarzian ((fun v => (L v : ℂ)) ∘ fun v : ℂ => v⁻¹) w :=
    potential_of_branch G F ho hLcomp hLcompD hAffine
  rw [hEq, KYCoarseInfinityPole.weighted_reciprocal hwo.1 hLa hLd, hLS,
    KYSchwarzianRoot.root_potential 6 hga hg₀ hgd hPow]
  norm_num [T]

end Bolza.KYBall.KYCoarsePhysicalInfinity

#print axioms Bolza.KYBall.KYCoarsePhysicalInfinity.at_infinity
