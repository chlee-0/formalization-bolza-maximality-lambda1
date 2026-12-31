/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarseLocalRoot
import Bolza.KYBall.KYCoarsePowerGerm

/-! For every ordinary value near a branch value, a small disk-coordinate
root gives a local inverse of the same normalized coarse projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarseLocalChartBranches

open Filter Metric Set Topology
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle pTriangle_isOpenQuotientMap)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedDeveloping (beta_projection)
open ThinPartCayleySchwarz (fromDisk fromDisk_zero fromDisk_analyticAt)

local notation "CC" => 𝓘(ℂ, ℂ)

set_option maxHeartbeats 700000 in
/-- The inverse power coordinate admits analytic root lifts at every point
near the marked value, in the exact finite or reciprocal sphere chart. -/
theorem exists_chart_branches (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (z : ℍ)
    (C : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hC : C ∈ IsManifold.maximalAtlas CC ω (OnePoint ℂ))
    (hs : N.map (pTriangle z) ∈ C.source) :
    let p := C (N.map (pTriangle z))
    let m := (powerChartAt z).degree
    ∃ B : ℂ → ℂ, B p = 0 ∧ AnalyticAt ℂ B p ∧ deriv B p ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] p, ∃ g : ℂ → ℂ, g w ≠ 0 ∧ ‖g w‖ < 1 ∧ AnalyticAt ℂ g w ∧
        deriv g w ≠ 0 ∧ (fun v => g v ^ m) =ᶠ[𝓝 w] B ∧
        (fun v => N.map (pTriangle (fromDisk z (g v)))) =ᶠ[𝓝 w] C.symm := by
  let p := C (N.map (pTriangle z))
  let m := (powerChartAt z).degree
  let J := fun u => N.map (pTriangle (fromDisk z u))
  have hm : 0 < m := (powerChartAt z).degree_pos
  obtain ⟨A, B, hA0, _, _, hB0, hBa, hBd, hAB, hProj⟩ :=
    KYCoarsePowerGerm.exists_regular_power_coordinates G F z C hC hs
  change A 0 = p at hA0
  rw [hA0] at hB0 hBa hBd hAB
  have hRead : (fun u => C (J u)) =ᶠ[𝓝 (0 : ℂ)] (fun u => A (u ^ m)) := by
    filter_upwards [hProj] with u hu
    change C (J u) = A (u ^ m)
    simpa only [beta_projection G F] using hu
  have hJ : ContinuousAt J 0 :=
    N.map.continuous.continuousAt.comp (pTriangle_isOpenQuotientMap.continuous.continuousAt.comp
      (fromDisk_analyticAt z 0 (by simp)).continuousAt)
  have hJ0 : J 0 ∈ C.source := by simpa only [J, fromDisk_zero] using hs
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp
    (hRead.and (hJ.eventually (C.open_source.mem_nhds hJ0)))
  let δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδr : δ ≤ r := min_le_left _ _
  have hSmall : ∀ᶠ w in 𝓝 p, B w ∈ ball 0 (δ ^ m) := by
    apply hBa.continuousAt.eventually
    rw [hB0]
    exact ball_mem_nhds _ (pow_pos hδ _)
  let R := hBa.hasStrictDerivAt.localInverse _ _ _ hBd
  have hInv : ∀ᶠ w in 𝓝 p, R (B w) = w := hBa.hasStrictDerivAt.eventually_left_inverse hBd
  have hInv0 : R 0 = p := by simpa only [hB0] using hInv.self_of_nhds
  refine ⟨B, hB0, hBa, hBd, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (hBa.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hBa.deriv.continuousAt.eventually_ne hBd).filter_mono nhdsWithin_le_nhds,
    hSmall.filter_mono nhdsWithin_le_nhds, hInv.filter_mono nhdsWithin_le_nhds,
    hAB.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with w hw hA hD hS hL hR
  have hw' : w ≠ p := hw
  have hBne : B w ≠ 0 := by
    intro he
    exact hw' (hL.symm.trans (by rw [he, hInv0]))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (B w) hm
  have hane : a ≠ 0 := by
    intro he
    rw [he, zero_pow hm.ne'] at ha
    exact hBne ha.symm
  have hna : ‖a‖ < δ := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg a) hδ.le hm.ne').mp
    rw [← norm_pow, ha]
    exact mem_ball_zero_iff.mp hS
  obtain ⟨g, hg0, hg, hgD, hgPow⟩ := KYCoarseLocalRoot.exists_germ m hm hA hD hane ha
  have hgNear : ∀ᶠ v in 𝓝 w, g v ∈ ball 0 r := by
    apply hg.continuousAt.eventually
    rw [hg0]
    exact isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hna.trans_le hδr))
  refine ⟨g, by simpa only [hg0] using hane, ?_, hg, hgD, hgPow, ?_⟩
  · rw [hg0]; exact hna.trans_le hδ1
  filter_upwards [hgNear, hgPow, hR] with v hv hp hright
  have hLocal := (hrSub hv).1
  have hval : C (J (g v)) = v := by
    change C (J (g v)) = A (g v ^ m) at hLocal
    change g v ^ m = B v at hp
    change A (B v) = v at hright
    exact hLocal.trans (by rw [hp, hright])
  change J (g v) = C.symm v
  calc
    J (g v) = C.symm (C (J (g v))) := (C.left_inv (hrSub hv).2).symm
    _ = C.symm v := congrArg C.symm hval

end Bolza.KYBall.KYCoarseLocalChartBranches

#print axioms Bolza.KYBall.KYCoarseLocalChartBranches.exists_chart_branches
