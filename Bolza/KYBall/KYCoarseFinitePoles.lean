/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarsePotential
import Bolza.KYBall.KYCoarseLocalChartBranches
import Bolza.KYBall.KYCoarsePowerDegrees
import Bolza.KYBall.KYSchwarzianDiskBranch
import Bolza.KYBall.KYSchwarzianRoot

/-! The weighted coefficients at the two finite branch values of the
descended Schwarzian of the actual coarse inverse. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYCoarseFinitePoles

open Filter Set Topology
open scoped UpperHalfPlane Manifold ContDiff
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe finiteChart_symm_apply)
open R2EOctagonBelyiSide.NormalizedChart (finiteChart_mem finiteChart_atlas)
open R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCayleySchwarz (fromDisk)
open KYCoarsePotential (ordinary potential potential_of_branch)
open KYRatioSchwarzian (schwarzian)

private theorem ordinary_of_ne {w : ℂ} (h₀ : w ≠ 0) (h₁ : w ≠ 1) : w ∈ ordinary := by
  simpa [ordinary, branchValues, h₀, h₁, OnePoint.coe_ne_infty]

private theorem finite_limit (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ) (p : ℂ) (n : ℕ)
    (hp : N.map (pTriangle z) = (p : OnePoint ℂ))
    (hm : (powerChartAt z).degree = n + 2)
    (hOrd : ∀ᶠ w in 𝓝[≠] p, w ∈ ordinary) :
    Tendsto (fun w => (w - p) ^ 2 * potential N w) (𝓝[≠] p)
      (𝓝 ((1 - ((n + 2 : ℂ)⁻¹) ^ 2) / 2)) := by
  have hs : N.map (pTriangle z) ∈ finiteChart.source := by
    rw [hp]
    exact finiteChart_mem p
  have hAtlas : finiteChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.subset_maximalAtlas finiteChart_atlas
  have hBranches := KYCoarseLocalChartBranches.exists_chart_branches G F z finiteChart hAtlas hs
  dsimp only at hBranches
  rw [hp, finiteChart_coe, hm] at hBranches
  obtain ⟨B, hB₀, hBa, hBd, hNear⟩ := hBranches
  apply (KYSchwarzianRoot.tendsto_regular_pole _ hBa hB₀ hBd).congr'
  filter_upwards [hNear, hOrd] with w hw ho
  obtain ⟨g, hzg, hDisk, hga, hgd, hPow, hProj⟩ := hw
  obtain ⟨hLa, hLd, hLS⟩ := KYSchwarzianDiskBranch.fromDisk_branch z hga hgd hDisk
  have hAffine : (fun v => N.map (pTriangle (fromDisk z (g v)))) =ᶠ[𝓝 w]
      (fun v => (v : OnePoint ℂ)) := by
    exact hProj.trans (Filter.Eventually.of_forall finiteChart_symm_apply)
  have hS := (potential_of_branch G F ho hLa hLd hAffine).trans hLS
  rw [hS, KYSchwarzianRoot.root_potential n hga hzg hgd hPow]

theorem at_zero (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    Tendsto (fun w => w ^ 2 * potential N w) (𝓝[≠] (0 : ℂ)) (𝓝 (63 / 128 : ℂ)) := by
  have hOrd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ordinary := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ≠ 1 from zero_ne_one))]
      with w h₀ h₁
    exact ordinary_of_ne h₀ h₁
  have hLim := finite_limit G F center 0 6 N.center_zero KYCoarsePowerDegrees.center_degree hOrd
  convert hLim using 1 <;> norm_num

theorem at_one (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) :
    Tendsto (fun w => (w - 1) ^ 2 * potential N w) (𝓝[≠] (1 : ℂ)) (𝓝 (3 / 8 : ℂ)) := by
  have hOrd : ∀ᶠ w in 𝓝[≠] (1 : ℂ), w ∈ ordinary := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero))]
      with w h₁ h₀
    exact ordinary_of_ne h₀ h₁
  have hLim := finite_limit G F midpoint 1 0 N.midpoint_one KYCoarsePowerDegrees.midpoint_degree hOrd
  convert hLim using 1 <;> norm_num

end Bolza.KYBall.KYCoarseFinitePoles

#print axioms Bolza.KYBall.KYCoarseFinitePoles.at_zero
#print axioms Bolza.KYBall.KYCoarseFinitePoles.at_one
