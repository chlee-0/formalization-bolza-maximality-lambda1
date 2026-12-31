/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.FilledChart

/-! The topological power atlas on the actual triangle quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TriangleCharts

open Topology Set Metric
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.FilledChart
open Bolza.R2EOctagonBelyiSide.LocalPower
open Bolza.R2EOctagonBelyiSide.PowerDisk
open Bolza.R2EOctagonBelyiSide.TriangleProper
open ThinPartEmbeddedCollar (ambientProjection)

theorem stabilizer_generator (z : ℍ) :
    ∃ g : triangleGroup, 0 < orderOf g ∧
      MulAction.stabilizer triangleGroup z = Subgroup.zpowers g := by
  let S := MulAction.stabilizer triangleGroup z
  letI deckCyclic : IsCyclic DeckGroup := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨q r, top_unique (fun g _ => q_generator g)⟩
  have h : IsCyclic S := by
    apply isCyclic_of_injective (q.comp S.subtype)
    intro g k he
    exact Subtype.ext (stabilizer_injects z g.property k.property he)
  obtain ⟨g, hg⟩ := S.isCyclic_iff_exists_zpowers_eq_top.mp h
  have hm : g ∈ S := hg ▸ Subgroup.mem_zpowers g
  letI finiteStabilizer : Finite S :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := triangleGroup) z).to_subtype
  have hf : IsOfFinOrder g := S.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hm⟩ : S))
  exact ⟨g, orderOf_pos_iff.mpr hf, hg.symm⟩

/-- The local chart at an upstairs point, retaining its powered coordinate formula. -/
structure PowerChartAt (z : ℍ) where
  degree : ℕ
  degree_pos : 0 < degree
  stabilizer_card : Nat.card (MulAction.stabilizer triangleGroup z) = degree
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  chart : OpenPartialHomeomorph TriangleQuotient ℂ
  source_eq : chart.source = orbitDisk z radius
  target_eq : chart.target = ball 0 (radius ^ degree)
  chart_projection : ∀ w ∈ upstairsDisk z radius,
    chart (pTriangle w) = powerCoordinate z degree w

theorem powerChartAt_nonempty (z : ℍ) : Nonempty (PowerChartAt z) := by
  obtain ⟨g, hg, hgen⟩ := stabilizer_generator z
  obtain ⟨δ, hδ, hδ1, e, hsource, htarget, he⟩ :=
    exists_filledPowerPartialChart z g (orderOf g) hg rfl hgen
  have hcard : Nat.card (MulAction.stabilizer triangleGroup z) = orderOf g := by
    rw [hgen, Nat.card_zpowers]
  exact ⟨⟨orderOf g, hg, hcard, δ, hδ, hδ1, e, hsource, htarget, he⟩⟩

def powerChartAt (z : ℍ) : PowerChartAt z := Classical.choice (powerChartAt_nonempty z)

theorem PowerChartAt.center_mem_source {z : ℍ} (P : PowerChartAt z) :
    pTriangle z ∈ P.chart.source := by
  rw [P.source_eq]
  refine ⟨z, ?_, rfl⟩
  change ThinPartCayleySchwarz.toDisk z (z : ℂ) ∈ ball 0 P.radius
  rw [show ThinPartCayleySchwarz.toDisk z (z : ℂ) = 0 by
    simp [ThinPartCayleySchwarz.toDisk]]
  exact mem_ball_self P.radius_pos

/-- The charts cover the original quotient topology. Their holomorphic transitions
are a separate analytic assertion. -/
instance triangleChartedSpace : ChartedSpace ℂ TriangleQuotient where
  atlas := {e | ∃ z : ℍ, e = (powerChartAt z).chart}
  chartAt q := (powerChartAt q.out).chart
  mem_chart_source q := by
    simpa only [ambientProjection, Quotient.out_eq] using (powerChartAt q.out).center_mem_source
  chart_mem_atlas q := ⟨q.out, rfl⟩

end Bolza.R2EOctagonBelyiSide.TriangleCharts
