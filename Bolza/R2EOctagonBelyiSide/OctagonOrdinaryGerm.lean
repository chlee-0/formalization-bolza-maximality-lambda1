/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedChart
import Mathlib.Algebra.Group.Subgroup.Finite

/-! In the ordinary locus the triangle chart has degree one, so the Cayley
inverse supplies the holomorphic inverse germ of the normalized map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm

open Set Filter Topology Metric
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open Bolza.R2EOctagonBelyiSide.NormalizedChart (powerChart_zero powerChart_atlas)
open Bolza.R2EOctagonBelyiSide.PowerDisk (upstairsDisk upstairsDisk_open)
open Bolza.R2EOctagonBelyiSide.LocalPower (powerCoordinate)
open Bolza.R2EOctagonBelyiSide.OctagonComplex (pOct_analytic pOct_complex_localDiffeomorph)
open Bolza.R2EOctagonBelyiSide.BranchIsolation (regularValues_pTriangle_iff)
open Bolza.R2EOctagonBelyiSide.MarkedValues (regularValues_eq_marked_compl)
open ThinPartCayleySchwarz (toDisk fromDisk fromDisk_analyticAt fromDisk_toDisk)

local notation "IC" => 𝓘(ℂ)

theorem degree_one_of_ordinary (N : Normalization) (z : ℍ)
    (hz : betaOct N (pOct z) ∈ branchValuesᶜ) : (powerChartAt z).degree = 1 := by
  have h : pTriangle z ∈ RegularCover.regularValues := by
    rw [regularValues_eq_marked_compl]
    let D : Set TriangleQuotient :=
      {pTriangle Points.center, pTriangle Points.midpoint, pTriangle Vertex.vertex}
    have hn : N.map.toHomeomorph.symm ⁻¹' Dᶜ = branchValuesᶜ := normalized_regular N
    have hb : betaOct N (pOct z) ∈ N.map.toHomeomorph.symm ⁻¹' Dᶜ := by
      rw [hn]
      exact hz
    change N.map.toHomeomorph.symm (N.map.toHomeomorph (pTriangle z)) ∈ Dᶜ at hb
    rw [N.map.toHomeomorph.symm_apply_apply] at hb
    exact hb
  have hbot : MulAction.stabilizer triangleGroup z = ⊥ := by
    refine le_antisymm (fun g hg => Subgroup.mem_bot.mpr ?_) bot_le
    exact (regularValues_pTriangle_iff z).mp h g ((MulAction.mem_stabilizer_iff).mp hg)
  rw [← (powerChartAt z).stabilizer_card, hbot, Subgroup.card_bot]

private theorem upstairs_left_inverse (N : Normalization) (z : ℍ)
    (hdegree : (powerChartAt z).degree = 1) :
    ∀ᶠ w in 𝓝 z, fromDisk z ((powerChartAt z).chart
      (N.map.symm (betaOct N (pOct w)))) = w := by
  let P := powerChartAt z
  have hz : z ∈ upstairsDisk z P.radius := by
    change toDisk z (z : ℂ) ∈ ball 0 P.radius
    simpa [ThinPartCayleySchwarz.toDisk] using (mem_ball_self P.radius_pos : (0 : ℂ) ∈ ball 0 P.radius)
  filter_upwards [(upstairsDisk_open z P.radius).mem_nhds hz] with w hw
  change fromDisk z (P.chart (N.map.symm (N.map (pTriangle w)))) = w
  have hP : P.degree = 1 := hdegree
  rw [N.map.symm_apply_apply, P.chart_projection w hw, powerCoordinate, hP, pow_one]
  exact fromDisk_toDisk z w

theorem betaOct_left_inverse_germ (N : Normalization) (x : XOct)
    (hx : betaOct N x ∈ branchValuesᶜ) :
    ∃ s : OnePoint ℂ → XOct, ContMDiffAt IC IC ω s (betaOct N x) ∧
      (s ∘ betaOct N) =ᶠ[𝓝 x] id := by
  obtain ⟨z, rfl⟩ : ∃ z : ℍ, pOct z = x := ⟨x.out, Quotient.out_eq x⟩
  let P := powerChartAt z
  let t : OnePoint ℂ → ℂ := P.chart ∘ N.map.symm
  let s : OnePoint ℂ → XOct := pOct ∘ fromDisk z ∘ t
  have hbase : N.map.symm (betaOct N (pOct z)) = pTriangle z :=
    N.map.symm_apply_apply (pTriangle z)
  have ht : t (betaOct N (pOct z)) = 0 := by
    change P.chart (N.map.symm (betaOct N (pOct z))) = 0
    rw [hbase, powerChart_zero]
  have hchart : ContMDiffAt IC IC ω P.chart (N.map.symm (betaOct N (pOct z))) := by
    rw [hbase]
    exact contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (powerChart_atlas z)) P.center_mem_source
  have hc : ContMDiffAt IC IC ω t (betaOct N (pOct z)) :=
    hchart.comp _ (N.map.symm.contMDiff_toFun _)
  have hfrom : ContMDiffAt IC IC ω (fromDisk z) (t (betaOct N (pOct z))) := by
    rw [ht]
    exact fromDisk_analyticAt z 0 (by simp)
  refine ⟨s, (pOct_analytic _).comp _ (hfrom.comp _ hc), ?_⟩
  let b := pOct_complex_localDiffeomorph z
  have hb : b.localInverse (pOct z) = z := b.localInverse_left_inv b.localInverse_mem_target
  have hT : Tendsto b.localInverse (𝓝 (pOct z)) (𝓝 z) := by
    have h : Tendsto b.localInverse (𝓝 (pOct z)) (𝓝 (b.localInverse (pOct z))) :=
      b.continuousAt_localInverse
    rw [hb] at h
    exact h
  have hleft := hT.eventually (upstairs_left_inverse N z (degree_one_of_ordinary N z hx))
  filter_upwards [b.localInverse_eventuallyEq_right, hleft] with y hy hly
  change pOct (b.localInverse y) = y at hy
  change fromDisk z (t (betaOct N (pOct (b.localInverse y)))) = b.localInverse y at hly
  rw [hy] at hly
  change pOct (fromDisk z (t (betaOct N y))) = y
  rw [hly, hy]

end Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm
