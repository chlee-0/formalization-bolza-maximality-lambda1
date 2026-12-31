/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Character
public import Bolza.R2EOctagonBelyiSide.Vertex
public import Bolza.R2EOctagonBelyiSide.OctagonComplex
public import Bolza.R2EOctagonBelyiSide.Compact
public import Bolza.R2EOctagonBelyiSide.RegularCover
public import Bolza.R2EOctagonBelyiSide.MarkedFibers
public import Bolza.R2EOctagonBelyiSide.MidpointFiber
public import Bolza.R2EOctagonBelyiSide.TriangleProper
public import Bolza.R2EOctagonBelyiSide.DeckComplex
public import Bolza.R2EOctagonBelyiSide.MarkedStabilizers
public import Bolza.R2EOctagonBelyiSide.LocalPower
public import Bolza.R2EOctagonBelyiSide.FilledChart
public import Bolza.R2EOctagonBelyiSide.TriangleCharts
public import Bolza.R2EOctagonBelyiSide.TriangleComplex
public import Bolza.R2EOctagonBelyiSide.BranchIsolation
public import Bolza.R2EOctagonBelyiSide.TriangleSector
public import Bolza.R2EOctagonBelyiSide.CenterRotation
public import Bolza.R2EOctagonBelyiSide.SideHalfTurn
public import Bolza.R2EOctagonBelyiSide.MarkedValues
public import Bolza.R2EOctagonBelyiSide.SectorQuotient
public import Bolza.R2EOctagonBelyiSide.SectorDisk
public import Bolza.R2EOctagonBelyiSide.TriangleSphere
public import Bolza.R2EOctagonBelyiSide.SphereComplex
public import Bolza.R2EOctagonBelyiSide.DeckMonodromy
public import Bolza.R2EOctagonBelyiSide.LocalRootFactor
public import Bolza.R2EOctagonBelyiSide.MarkedTurns
public import Bolza.R2EOctagonBelyiSide.R2FInterface
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.NormNum

/-! The normalized triangle action and the arithmetic octagon quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide

open scoped UpperHalfPlane
open Action Character Vertex

/-- The presentation with `true` the center generator and `false` the midpoint generator. -/
def triangleRelations : Set (FreeGroup Bool) :=
  {FreeGroup.of true ^ 8, FreeGroup.of false ^ 2, (FreeGroup.of true * FreeGroup.of false) ^ 8}

def triangleGenerator : Bool → triangleGroup
  | true => r
  | false => h

theorem respects_relations (w : FreeGroup Bool) (hw : w ∈ triangleRelations) :
    FreeGroup.lift triangleGenerator w = 1 := by
  simp only [triangleRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · simpa only [map_pow, FreeGroup.lift_apply_of, triangleGenerator] using r_pow_eight
  · simpa only [map_pow, FreeGroup.lift_apply_of, triangleGenerator] using h_pow_two
  · simpa only [map_mul, map_pow, FreeGroup.lift_apply_of, triangleGenerator] using product_pow_eight

/-- The abstract triangle relations act by the specified matrix motions on the upper half-plane. -/
def presentedAction : PresentedGroup triangleRelations →* triangleGroup :=
  PresentedGroup.toGroup respects_relations

theorem presentedAction_surjective : Function.Surjective presentedAction := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← generated, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · refine ⟨PresentedGroup.of true, ?_⟩
    simp only [presentedAction, PresentedGroup.toGroup.of, triangleGenerator]
  · refine ⟨PresentedGroup.of false, ?_⟩
    simp only [presentedAction, PresentedGroup.toGroup.of, triangleGenerator]

theorem center_generator_order : orderOf r = 8 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one r_pow_eight)
  simpa only [q_r_order] using orderOf_map_dvd q r

theorem midpoint_generator_order : orderOf h = 2 := by
  refine orderOf_eq_prime h_pow_two ?_
  intro he
  have hχ := congrArg character he
  rw [character_h, map_one] at hχ
  have hne : (Multiplicative.ofAdd (4 : ZMod 8)) ≠ 1 := by decide +kernel
  exact hne hχ

theorem center_chart_degree (P : TriangleCharts.PowerChartAt Points.center) : P.degree = 8 := by
  rw [← P.stabilizer_card, MarkedStabilizers.center_stabilizer, Nat.card_zpowers,
    center_generator_order]

theorem midpoint_chart_degree (P : TriangleCharts.PowerChartAt Points.midpoint) : P.degree = 2 := by
  rw [← P.stabilizer_card, MarkedStabilizers.midpoint_stabilizer, Nat.card_zpowers,
    midpoint_generator_order]

theorem vertex_generator_order : orderOf (r * h) = 8 := by
  apply orderOf_eq_of_pow_and_pow_div_prime product_pow_eight
  intro p hp hdiv
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ) ^ 3 from hdiv))
  subst p
  intro he
  change (r * h) ^ (4 : ℕ) = 1 at he
  have hχ : character ((r * h) ^ (4 : ℕ)) = character 1 := congrArg character he
  have hne : ((Multiplicative.ofAdd (1 : ZMod 8) * Multiplicative.ofAdd 4) ^ (4 : ℕ)) ≠ 1 := by
    decide +kernel
  exact hne (by
    simpa only [map_pow character, map_mul character, map_one character, character_r, character_h]
      using hχ)

theorem center_power_fibers :
    ∃ ρ > 0, ∀ w ∈ Metric.ball Points.center ρ, ∀ v ∈ Metric.ball Points.center ρ,
      pTriangle w = pTriangle v ↔
        LocalPower.powerCoordinate Points.center 8 w = LocalPower.powerCoordinate Points.center 8 v :=
  LocalPower.exists_powerCoordinate_ball Points.center r 8 (by norm_num)
    center_generator_order MarkedStabilizers.center_stabilizer

theorem midpoint_power_fibers :
    ∃ ρ > 0, ∀ w ∈ Metric.ball Points.midpoint ρ, ∀ v ∈ Metric.ball Points.midpoint ρ,
      pTriangle w = pTriangle v ↔
        LocalPower.powerCoordinate Points.midpoint 2 w = LocalPower.powerCoordinate Points.midpoint 2 v :=
  LocalPower.exists_powerCoordinate_ball Points.midpoint h 2 (by norm_num)
    midpoint_generator_order MarkedStabilizers.midpoint_stabilizer

theorem vertex_power_fibers :
    ∃ ρ > 0, ∀ w ∈ Metric.ball vertex ρ, ∀ v ∈ Metric.ball vertex ρ,
      pTriangle w = pTriangle v ↔
        LocalPower.powerCoordinate vertex 8 w = LocalPower.powerCoordinate vertex 8 v :=
  LocalPower.exists_powerCoordinate_ball vertex (r * h) 8 (by norm_num)
    vertex_generator_order MarkedStabilizers.vertex_stabilizer

theorem center_power_chart :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ e : OpenPartialHomeomorph TriangleQuotient ℂ,
      e.source = FilledChart.orbitDisk Points.center δ ∧ e.target = Metric.ball 0 (δ ^ 8) ∧
        ∀ w ∈ PowerDisk.upstairsDisk Points.center δ,
          e (pTriangle w) = LocalPower.powerCoordinate Points.center 8 w :=
  FilledChart.exists_filledPowerPartialChart Points.center r 8 (by norm_num)
    center_generator_order MarkedStabilizers.center_stabilizer

theorem midpoint_power_chart :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ e : OpenPartialHomeomorph TriangleQuotient ℂ,
      e.source = FilledChart.orbitDisk Points.midpoint δ ∧ e.target = Metric.ball 0 (δ ^ 2) ∧
        ∀ w ∈ PowerDisk.upstairsDisk Points.midpoint δ,
          e (pTriangle w) = LocalPower.powerCoordinate Points.midpoint 2 w :=
  FilledChart.exists_filledPowerPartialChart Points.midpoint h 2 (by norm_num)
    midpoint_generator_order MarkedStabilizers.midpoint_stabilizer

theorem vertex_power_chart :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ e : OpenPartialHomeomorph TriangleQuotient ℂ,
      e.source = FilledChart.orbitDisk vertex δ ∧ e.target = Metric.ball 0 (δ ^ 8) ∧
        ∀ w ∈ PowerDisk.upstairsDisk vertex δ,
          e (pTriangle w) = LocalPower.powerCoordinate vertex 8 w :=
  FilledChart.exists_filledPowerPartialChart vertex (r * h) 8 (by norm_num)
    vertex_generator_order MarkedStabilizers.vertex_stabilizer

theorem character_ker : character.ker = cyclicSides :=
  (R2AOctagonGenerators.CyclicKernel.cyclicSides_eq_ker r h generated
    r_pow_eight h_pow_two product_pow_eight character character_r character_h).symm

/-- The concrete covering kernel is literally the effective native arithmetic group. -/
theorem character_ker_map : character.ker.map triangleGroup.subtype = octagonGroup := by
  rw [character_ker, sides_map]

end Bolza.R2EOctagonBelyiSide
