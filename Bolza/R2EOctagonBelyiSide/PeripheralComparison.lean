/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedTurns
public import Bolza.R2EOctagonBelyiSide
public import Bolza.R2DCurvePeripheralMonodromy

/-! Compare the two positive peripheral actions with the curve calculation at the same base point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.PeripheralComparison

open Topology
open scoped UpperHalfPlane
open Bolza.R2CCyclicCoverIdentification.Base (U)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.CommonBase
open Bolza.R2EOctagonBelyiSide.Deck (DeckGroup)
open Bolza.R2EOctagonBelyiSide.DeckMonodromy
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.NormalizedTurns
open Bolza.R2EOctagonBelyiSide.PeripheralPaths
open Bolza.R2EOctagonBelyiSide.PowerTurn
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open ThinPartCayleySchwarz (toDisk)

theorem deckGroup_mul_comm (g h : DeckGroup) : g * h = h * g := by
  let e := zmodMulEquivOfGenerator q_generator q_card
  obtain ⟨x, rfl⟩ := e.surjective g
  obtain ⟨y, rfl⟩ := e.surjective h
  exact (e.map_mul x y).symm.trans ((congrArg e (mul_comm x y)).trans (e.map_mul y x))

/-- A cyclic deck displacement on one point determines the displacement on the entire fiber. -/
theorem monodromy_eq_deck_of_one (N : Normalization) (γ : FundamentalGroup U basePt)
    (g : DeckGroup) (a : Fiber N) (ha : monodromy N γ a = fiberDeck N g a)
    (b : Fiber N) : monodromy N γ b = fiberDeck N g b := by
  obtain ⟨k, rfl⟩ := (fiberNumbering N a).surjective b
  let d := zmodMulEquivOfGenerator q_generator q_card (Multiplicative.ofAdd k)
  rw [fiberNumbering_apply]
  change monodromy N γ (fiberDeck N d a) = fiberDeck N g (fiberDeck N d a)
  have he : monodromy N γ (fiberDeck N d a) = fiberDeck N d (monodromy N γ a) :=
    monodromy_deck N γ.asHom d a
  calc
    _ = fiberDeck N d (monodromy N γ a) := he
    _ = fiberDeck N d (fiberDeck N g a) := congrArg (fiberDeck N d) ha
    _ = fiberDeck N (d * g) a := (fiberDeck_mul N d g a).symm
    _ = fiberDeck N (g * d) a := congrArg (fun t => fiberDeck N t a) (deckGroup_mul_comm d g)
    _ = _ := fiberDeck_mul N g d a

theorem monodromy_center_deck (N : Normalization) (a : Fiber N) :
    monodromy N periph0 a = fiberDeck N (q r) a := by
  let z := Points.center
  have hm : N.map (pTriangle z) = (mark false : OnePoint ℂ) := N.center_zero
  have hg (w : ℍ) : toDisk z ((r : ℍ ≃ᵢ ℍ) w) =
      rootTurn (powerChartAt z).degree 1 * toDisk z w := by
    rw [center_chart_degree (powerChartAt z), rootTurn_eight_one]
    exact CenterRotation.cayley_center_generator w
  obtain ⟨ρ, hρ, hsmall, L, hp, he⟩ := normalized_circle_lift N z false hm r hg
  obtain ⟨b, hb⟩ := peripheral_of_small_lift N false ρ hρ hsmall (q r) L hp he
  exact monodromy_eq_deck_of_one N periph0 (q r) b hb a

theorem monodromy_midpoint_deck (N : Normalization) (a : Fiber N) :
    monodromy N periph1 a = fiberDeck N (q r ^ (4 : ℕ)) a := by
  let z := Points.midpoint
  have hm : N.map (pTriangle z) = (mark true : OnePoint ℂ) := N.midpoint_one
  have hg (w : ℍ) : toDisk z ((h : ℍ ≃ᵢ ℍ) w) =
      rootTurn (powerChartAt z).degree 1 * toDisk z w := by
    rw [midpoint_chart_degree (powerChartAt z), rootTurn_two_one]
    exact MarkedTurns.cayley_midpoint_halfTurn w
  obtain ⟨ρ, hρ, hsmall, L, hp, he⟩ := normalized_circle_lift N z true hm h hg
  obtain ⟨b, hb⟩ := peripheral_of_small_lift N true ρ hρ hsmall (q h) L hp he
  rw [← q_halfTurn]
  exact monodromy_eq_deck_of_one N periph1 (q h) b hb a

theorem fiberNumbering_rotation_pow (N : Normalization) (a : Fiber N) (n : ℕ) (k : ZMod 8) :
    fiberDeck N (q r ^ n) (fiberNumbering N a k) = fiberNumbering N a (k + (n : ZMod 8)) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, add_zero]
    apply Subtype.ext
    apply Subtype.ext
    exact one_smul DeckGroup (fiberNumbering N a k).val.val
  | succ n ih =>
    rw [pow_succ', fiberDeck_mul, ih, fiberNumbering_rotation, Nat.cast_succ, add_assoc]

/-- Positive monodromy about 0 in the normalization supplied by the conformal sphere. -/
theorem monodromy_periph0 (N : Normalization) (a : Fiber N) (k : ZMod 8) :
    monodromy N periph0 (fiberNumbering N a k) = fiberNumbering N a (k + 1) :=
  (monodromy_center_deck N _).trans (fiberNumbering_rotation N a k)

/-- Positive monodromy about 1 in the same deck numbering. -/
theorem monodromy_periph1 (N : Normalization) (a : Fiber N) (k : ZMod 8) :
    monodromy N periph1 (fiberNumbering N a k) = fiberNumbering N a (k + 4) := by
  rw [monodromy_midpoint_deck]
  simpa only [Nat.cast_ofNat] using fiberNumbering_rotation_pow N a 4 k

/-- Every choice of octagon label zero identifies the two positive peripheral
actions with R2d. A global filled biholomorphism is a separate interface. -/
theorem peripheral_equiv (N : Normalization) (a : Fiber N) :
    ∃ e : Fiber N ≃ R2DCurvePeripheralMonodromy.Fiber.Fiber,
      (∀ x : Fiber N, e (monodromy N periph0 x) = R2DCurvePeripheralMonodromy.monodromy periph0 (e x)) ∧
      (∀ x : Fiber N, e (monodromy N periph1 x) = R2DCurvePeripheralMonodromy.monodromy periph1 (e x)) := by
  let b := fiberNumbering N a
  let c := R2DCurvePeripheralMonodromy.Fiber.fiberEquiv
  let e := b.symm.trans c
  have he (k : ZMod 8) : e (b k) = R2DCurvePeripheralMonodromy.Fiber.fiberPoint k := by
    change c (b.symm (b k)) = _
    rw [b.symm_apply_apply]
    exact R2DCurvePeripheralMonodromy.Fiber.fiberEquiv_apply k
  refine ⟨e, ?_, ?_⟩
  · intro x
    obtain ⟨k, rfl⟩ := b.surjective x
    calc
      e (monodromy N periph0 (b k)) = e (b (k + 1)) :=
        congrArg e (monodromy_periph0 N a k)
      _ = R2DCurvePeripheralMonodromy.Fiber.fiberPoint (k + 1) := he _
      _ = R2DCurvePeripheralMonodromy.monodromy periph0 (e (b k)) :=
        (R2DCurvePeripheralMonodromy.monodromy_periph0 k).symm.trans
          (congrArg (R2DCurvePeripheralMonodromy.monodromy periph0) (he k).symm)
  · intro x
    obtain ⟨k, rfl⟩ := b.surjective x
    calc
      e (monodromy N periph1 (b k)) = e (b (k + 4)) :=
        congrArg e (monodromy_periph1 N a k)
      _ = R2DCurvePeripheralMonodromy.Fiber.fiberPoint (k + 4) := he _
      _ = R2DCurvePeripheralMonodromy.monodromy periph1 (e (b k)) :=
        (R2DCurvePeripheralMonodromy.monodromy_periph1 k).symm.trans
          (congrArg (R2DCurvePeripheralMonodromy.monodromy periph1) (he k).symm)

theorem ordinary_base_fiber_nonempty (N : Normalization) : Nonempty (Fiber N) := by
  let y : OnePoint ℂ := ((basePt : ℂ) : OnePoint ℂ)
  obtain ⟨x, hx⟩ := triangleMap_surjective (N.map.symm y)
  have hβ : betaOct N x = y :=
    (congrArg N.map hx).trans (N.map.apply_symm_apply y)
  have hreg : betaOct N x ∈ branchValuesᶜ := by
    rw [hβ]
    exact (coe_mem_regular_iff _).mpr basePt.property
  let a : RegularOctagon N := ⟨x, hreg⟩
  exact ⟨⟨a, regularProjection_eq_coe N a basePt hβ⟩⟩

/-- The only input is the unmarked conformal equivalence.
The conclusion gives the marked normalization and the peripheral comparison
on the common ordinary fiber. The extension to a filled biholomorphism is not in this file. -/
theorem peripheral_equiv_of_conformalSphere (F : ConformalSphere) :
    ∃ (N : Normalization) (e : Fiber N ≃ R2DCurvePeripheralMonodromy.Fiber.Fiber),
      (∀ x : Fiber N, e (monodromy N periph0 x) = R2DCurvePeripheralMonodromy.monodromy periph0 (e x)) ∧
      (∀ x : Fiber N, e (monodromy N periph1 x) = R2DCurvePeripheralMonodromy.monodromy periph1 (e x)) := by
  obtain ⟨N⟩ := normalization_of_conformalSphere F
  obtain ⟨a⟩ := ordinary_base_fiber_nonempty N
  exact ⟨N, peripheral_equiv N a⟩

end Bolza.R2EOctagonBelyiSide.PeripheralComparison
