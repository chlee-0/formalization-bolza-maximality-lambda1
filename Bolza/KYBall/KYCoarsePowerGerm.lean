/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.R2EOctagonBelyiSide.NormalizedChart

/-! The actual marked Belyi projection in a regular target coordinate is a
power of the centered Cayley coordinate followed by a regular analytic germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarsePowerGerm

open Filter Set Topology
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle TriangleQuotient)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open R2EOctagonBelyiSide.NormalizedChart (powerChart_zero powerChart_atlas)
open R2EOctagonBelyiSide.PowerDisk (upstairsDisk)
open R2EOctagonBelyiSide.LocalPower (powerCoordinate)
open R2EOctagonBelyiSide.CayleyRotation (toDisk_fromDisk)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2CCyclicCoverIdentification (betaC)
open OctagonMarkedDeveloping (comparisonIsometry beta_projection)
open ThinPartCayleySchwarz (fromDisk)

local notation "CC" => 𝓘(ℂ, ℂ)

/-- The ordinary coordinates on each side of the stabilizer power give
inverse analytic germs in any regular chart of the target sphere. -/
theorem exists_regular_power_coordinates (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ)
    (C : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hC : C ∈ IsManifold.maximalAtlas CC ω (OnePoint ℂ))
    (hs : N.map (pTriangle z) ∈ C.source) :
    ∃ A B : ℂ → ℂ, A 0 = C (N.map (pTriangle z)) ∧
      AnalyticAt ℂ A 0 ∧ deriv A 0 ≠ 0 ∧ B (A 0) = 0 ∧
      AnalyticAt ℂ B (A 0) ∧ deriv B (A 0) ≠ 0 ∧
      A ∘ B =ᶠ[𝓝 (A 0)] id ∧
      (fun u => C (betaC (G.projection (comparisonIsometry G F (fromDisk z u))))) =ᶠ[𝓝 (0 : ℂ)]
        fun u => A (u ^ (powerChartAt z).degree) := by
  let P := powerChartAt z
  let A : ℂ → ℂ := C ∘ N.map ∘ P.chart.symm
  let B : ℂ → ℂ := P.chart ∘ N.map.symm ∘ C.symm
  have hP := IsManifold.subset_maximalAtlas (I := CC) (n := ω) (powerChart_atlas z)
  have hCenter : P.chart (pTriangle z) = 0 := powerChart_zero z
  have hZero : (0 : ℂ) ∈ P.chart.target := hCenter ▸ P.chart.map_source P.center_mem_source
  have hP0 : P.chart.symm 0 = pTriangle z := by
    rw [← hCenter, P.chart.left_inv P.center_mem_source]
  have hA0 : A 0 = C (N.map (pTriangle z)) := by simp [A, hP0]
  have hExt : AnalyticAt ℂ A 0 := by
    have hInv := contMDiffAt_symm_of_mem_maximalAtlas hP hZero
    have hF := (N.map.contMDiff_toFun (P.chart.symm 0)).comp 0 hInv
    have hChart : ContMDiffAt CC CC ω C (N.map (P.chart.symm 0)) := by
      rw [hP0]
      exact contMDiffAt_of_mem_maximalAtlas hC hs
    exact (contMDiffAt_iff_contDiffAt.mp (hChart.comp 0 hF)).analyticAt
  have hB : AnalyticAt ℂ B (A 0) := by
    rw [hA0]
    let w := C (N.map (pTriangle z))
    have hInv := contMDiffAt_symm_of_mem_maximalAtlas hC (C.map_source hs)
    have hF := (N.map.symm.contMDiff_toFun (C.symm w)).comp w hInv
    have hChart : ContMDiffAt CC CC ω P.chart (N.map.symm (C.symm w)) := by
      rw [show C.symm w = N.map (pTriangle z) from C.left_inv hs, N.map.symm_apply_apply]
      exact contMDiffAt_of_mem_maximalAtlas hP P.center_mem_source
    exact (contMDiffAt_iff_contDiffAt.mp (hChart.comp w hF)).analyticAt
  have hLaw : B ∘ A =ᶠ[𝓝 (0 : ℂ)] id := by
    have hN : ContinuousAt (N.map ∘ P.chart.symm) (0 : ℂ) :=
      N.map.continuous.continuousAt.comp (P.chart.symm.continuousAt hZero)
    have hSrc : N.map (P.chart.symm 0) ∈ C.source := hP0.symm ▸ hs
    filter_upwards [P.chart.open_target.mem_nhds hZero, hN.eventually (C.open_source.mem_nhds hSrc)]
      with u hu ht
    have ht' : N.map (P.chart.symm u) ∈ C.source := ht
    change P.chart (N.map.symm (C.symm (C (N.map (P.chart.symm u))))) = u
    rw [C.left_inv ht', N.map.symm_apply_apply, P.chart.right_inv hu]
  have hComp : HasDerivAt (B ∘ A) (deriv B (A 0) * deriv A 0) 0 :=
    hB.differentiableAt.hasDerivAt.comp 0 hExt.differentiableAt.hasDerivAt
  have hD := hComp.congr_of_eventuallyEq hLaw.symm
  have hProd : deriv B (A 0) * deriv A 0 = 1 := by rw [← hD.deriv, deriv_id]
  have hProdNe : deriv B (A 0) * deriv A 0 ≠ 0 := by rw [hProd]; exact one_ne_zero
  have hDA : deriv A 0 ≠ 0 := (mul_ne_zero_iff.mp hProdNe).2
  have hDB : deriv B (A 0) ≠ 0 := (mul_ne_zero_iff.mp hProdNe).1
  have hBa : B (A 0) = 0 := hLaw.self_of_nhds
  have hTarget : A 0 ∈ C.target := hA0.symm ▸ C.map_source hs
  have hCs : C.symm (A 0) = N.map (pTriangle z) := by rw [hA0, C.left_inv hs]
  have hBP : N.map.symm (C.symm (A 0)) ∈ P.chart.source := by
    rw [hCs, N.map.symm_apply_apply]
    exact P.center_mem_source
  have hAB : A ∘ B =ᶠ[𝓝 (A 0)] id := by
    have hL : ContinuousAt (N.map.symm ∘ C.symm) (A 0) :=
      N.map.symm.continuous.continuousAt.comp (C.symm.continuousAt hTarget)
    filter_upwards [C.open_target.mem_nhds hTarget, hL.eventually (P.chart.open_source.mem_nhds hBP)]
      with w hw ht
    have ht' : N.map.symm (C.symm w) ∈ P.chart.source := ht
    change C (N.map (P.chart.symm (P.chart (N.map.symm (C.symm w))))) = w
    rw [P.chart.left_inv ht', N.map.apply_symm_apply, C.right_inv hw]
  refine ⟨A, B, hA0, hExt, hDA, hBa, hB, hDB, hAB, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self P.radius_pos : (0 : ℂ) ∈ _)]
    with u hu
  have huRadius : ‖u‖ < P.radius := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  have hU : ‖u‖ < 1 := huRadius.trans P.radius_lt_one
  have hw : fromDisk z u ∈ upstairsDisk z P.radius := by
    change ThinPartCayleySchwarz.toDisk z (fromDisk z u) ∈ Metric.ball 0 P.radius
    rwa [toDisk_fromDisk z hU]
  have hp : pTriangle (fromDisk z u) ∈ P.chart.source := by
    rw [P.source_eq]
    exact ⟨_, hw, rfl⟩
  have hPow : P.chart (pTriangle (fromDisk z u)) = u ^ P.degree := by
    rw [P.chart_projection _ hw, powerCoordinate, toDisk_fromDisk z hU]
  change C (betaC (G.projection (comparisonIsometry G F (fromDisk z u)))) =
    C (N.map (P.chart.symm (u ^ P.degree)))
  rw [beta_projection, ← hPow, P.chart.left_inv hp]

/-- On the native developed cover, a regular target chart of the normalized
Belyi map has the power germ supplied by the actual stabilizer chart. -/
theorem exists_regular_power_germ (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ)
    (C : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hC : C ∈ IsManifold.maximalAtlas CC ω (OnePoint ℂ))
    (hs : N.map (pTriangle z) ∈ C.source) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ deriv A 0 ≠ 0 ∧
      (fun u => C (betaC (G.projection (comparisonIsometry G F (fromDisk z u))))) =ᶠ[𝓝 (0 : ℂ)]
        fun u => A (u ^ (powerChartAt z).degree) := by
  obtain ⟨A, _, _, hA, hDA, _, _, _, _, hPow⟩ :=
    exists_regular_power_coordinates G F z C hC hs
  exact ⟨A, hA, hDA, hPow⟩

end Bolza.KYBall.KYCoarsePowerGerm

#print axioms Bolza.KYBall.KYCoarsePowerGerm.exists_regular_power_germ
#print axioms Bolza.KYBall.KYCoarsePowerGerm.exists_regular_power_coordinates
