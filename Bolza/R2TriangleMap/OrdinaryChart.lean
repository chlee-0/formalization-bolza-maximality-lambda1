/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2ConformalSphere.ThreeCorners
import Bolza.R2EOctagonBelyiSide.NormalizedChart

/-! Over an ordinary point, the pulled-back germ in the upper half-plane tests
holomorphy in the actual triangle atlas. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.OrdinaryChart

open Filter Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2ConformalSphere.ThreeCorners (corners)
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient pTriangle triangleGroup)
open Bolza.R2EOctagonBelyiSide.BranchIsolation (regularValues_pTriangle_iff)
open Bolza.R2EOctagonBelyiSide.MarkedValues (regularValues_eq_marked_compl)
open Bolza.R2EOctagonBelyiSide.CayleyRotation (toDisk_fromDisk)
open Bolza.R2EOctagonBelyiSide.NormalizedChart (powerChart_atlas powerChart_zero)
open Bolza.R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open Bolza.R2EOctagonBelyiSide.LocalPower (powerCoordinate)
open Bolza.R2EOctagonBelyiSide.PowerDisk (upstairsDisk)
open ThinPartCayleySchwarz (toDisk fromDisk fromDisk_analyticAt fromDisk_toDisk)

local notation "IC" => 𝓘(ℂ)

theorem degree_one_of_not_corner {z : ℍ} (hz : pTriangle z ∉ corners) :
    (powerChartAt z).degree = 1 := by
  have hreg : pTriangle z ∈ R2EOctagonBelyiSide.RegularCover.regularValues := by
    rw [regularValues_eq_marked_compl]
    exact hz
  have hbot : MulAction.stabilizer triangleGroup z = ⊥ := by
    refine le_antisymm (fun g hg => Subgroup.mem_bot.mpr ?_) bot_le
    exact (regularValues_pTriangle_iff z).mp hreg g ((MulAction.mem_stabilizer_iff).mp hg)
  rw [← (powerChartAt z).stabilizer_card, hbot, Subgroup.card_bot]

private theorem zero_inverse (z : ℍ) : fromDisk z 0 = z := by
  have hzero : toDisk z (z : ℂ) = 0 := by simp [toDisk]
  rw [← hzero, fromDisk_toDisk]

theorem exists_ordinary_section {z : ℍ} (hz : pTriangle z ∉ corners) :
    ∃ s : TriangleQuotient → ℍ, s (pTriangle z) = z ∧
      MDifferentiableAt IC IC s (pTriangle z) ∧
      (pTriangle ∘ s) =ᶠ[𝓝 (pTriangle z)] id := by
  let P := powerChartAt z
  let s : TriangleQuotient → ℍ := fromDisk z ∘ P.chart
  have hpoint : P.chart (pTriangle z) = 0 := powerChart_zero z
  have hchart : ContMDiffAt IC IC ω P.chart (pTriangle z) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (powerChart_atlas z)) P.center_mem_source
  have hfrom : ContMDiffAt IC IC ω (fromDisk z) (P.chart (pTriangle z)) := by
    rw [hpoint]
    exact fromDisk_analyticAt z 0 (by simp)
  refine ⟨s, ?_, ((hfrom.comp _ hchart).mdifferentiableAt (by simp)), ?_⟩
  · change fromDisk z (P.chart (pTriangle z)) = z
    rw [hpoint, zero_inverse]
  · have hdegree : P.degree = 1 := degree_one_of_not_corner hz
    have hball : ∀ᶠ q in 𝓝 (pTriangle z), P.chart q ∈ ball (0 : ℂ) P.radius := by
      apply hchart.continuousAt.preimage_mem_nhds
      rw [hpoint]
      exact isOpen_ball.mem_nhds (mem_ball_self P.radius_pos)
    filter_upwards [P.chart.open_source.mem_nhds P.center_mem_source, hball] with q hq hb
    have ht : ‖P.chart q‖ < 1 := (mem_ball_zero_iff.mp hb).trans P.radius_lt_one
    have hinv : toDisk z (fromDisk z (P.chart q) : ℂ) = P.chart q := toDisk_fromDisk z ht
    have hw : s q ∈ upstairsDisk z P.radius := by
      change toDisk z (fromDisk z (P.chart q) : ℂ) ∈ ball 0 P.radius
      rwa [hinv]
    have hs : pTriangle (s q) ∈ P.chart.source := by
      rw [P.source_eq]
      exact ⟨s q, hw, rfl⟩
    apply P.chart.injOn hs hq
    rw [P.chart_projection _ hw, powerCoordinate, hdegree, pow_one]
    exact hinv

theorem mdifferentiableAt_of_pullback {F : TriangleQuotient → OnePoint ℂ} {z : ℍ}
    (hz : pTriangle z ∉ corners) (hF : MDifferentiableAt IC IC (F ∘ pTriangle) z) :
    MDifferentiableAt IC IC F (pTriangle z) := by
  obtain ⟨s, hs, hds, hsection⟩ := exists_ordinary_section hz
  have hp : MDifferentiableAt IC IC (F ∘ pTriangle) (s (pTriangle z)) := by
    rwa [hs]
  apply (hp.comp _ hds).congr_of_eventuallyEq
  exact hsection.mono fun q hq => congrArg F hq.symm

end Bolza.R2TriangleMap.OrdinaryChart
