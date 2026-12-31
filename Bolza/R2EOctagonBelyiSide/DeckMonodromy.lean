/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CommonBase

/-! Fiber labels of the normalized cover and compatibility of path lifting with the deck action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.DeckMonodromy

open Set Topology
open Bolza.R2CCyclicCoverIdentification.Base (U)
open Bolza.R2DCurvePeripheralMonodromy.Loops
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.CommonBase
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.MarkedValues
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.RegularCover

theorem betaOct_deck (N : Normalization) (g : DeckGroup) (x : XOct) :
    betaOct N (g • x) = betaOct N x :=
  congrArg N.map (triangleMap_deck_invariant g x)

def regularDeck (N : Normalization) (g : DeckGroup) (x : RegularOctagon N) : RegularOctagon N :=
  ⟨g • x.val, by
    change betaOct N (g • x.val) ∈ branchValuesᶜ
    rw [betaOct_deck]
    exact x.property⟩

theorem regularDeck_continuous (N : Normalization) (g : DeckGroup) :
    Continuous (regularDeck N g) :=
  ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _

@[simp] theorem regularProjection_deck (N : Normalization) (g : DeckGroup) (x : RegularOctagon N) :
    regularProjection N (regularDeck N g x) = regularProjection N x := by
  apply congrArg regularBaseHomeomorph.symm
  apply Subtype.ext
  exact betaOct_deck N g x.val

abbrev FiberOver (N : Normalization) (x : U) := (regularProjection N) ⁻¹' {x}

def fiberDeck (N : Normalization) {x : U} (g : DeckGroup) (a : FiberOver N x) : FiberOver N x :=
  ⟨regularDeck N g a.val, (regularProjection_deck N g a.val).trans a.property⟩

theorem monodromy_deck (N : Normalization) {x y : U} (γ : Path.Homotopic.Quotient x y)
    (g : DeckGroup) (a : FiberOver N x) :
    (regularProjection_covering N).monodromy γ (fiberDeck N g a) =
      fiberDeck N g ((regularProjection_covering N).monodromy γ a) := by
  obtain ⟨γ⟩ := γ
  let cov := regularProjection_covering N
  let Γ := cov.liftPath γ.toContinuousMap a.val (γ.source.trans a.property.symm)
  have hLift : regularProjection N ∘ Γ = γ :=
    cov.liftPath_lifts γ.toContinuousMap a.val _
  have hZero : Γ 0 = a.val := cov.liftPath_zero γ.toContinuousMap a.val _
  let D : C(RegularOctagon N, RegularOctagon N) := ⟨regularDeck N g, regularDeck_continuous N g⟩
  have hΓ : regularProjection N ∘ D.comp Γ = γ := by
    funext t
    change regularProjection N (regularDeck N g (Γ t)) = γ t
    rw [regularProjection_deck]
    exact congrFun hLift t
  have hstart : D.comp Γ 0 = (fiberDeck N g a).val :=
    congrArg (regularDeck N g) hZero
  have hEnd := cov.monodromy_eq_apply_one (γ := γ) (e := a) (Γ := Γ) hLift hZero
  apply Subtype.ext
  exact (cov.monodromy_eq_apply_one (γ := γ) (e := fiberDeck N g a)
    (Γ := D.comp Γ) hΓ hstart).trans (congrArg (regularDeck N g) hEnd.symm)

theorem regularDeck_stabilizer (N : Normalization) (a : RegularOctagon N) :
    MulAction.stabilizer DeckGroup a.val = ⊥ := by
  have hay : N.map.toHomeomorph.symm (betaOct N a.val) = triangleMap a.val :=
    N.map.toHomeomorph.symm_apply_apply (triangleMap a.val)
  have hreg : triangleMap a.val ∈ regularValues := by
    rw [regularValues_eq_marked_compl, ← hay]
    have hr : betaOct N a.val ∈ branchValuesᶜ := a.property
    exact Eq.mp (congrArg (fun s : Set (OnePoint ℂ) => betaOct N a.val ∈ s)
      (normalized_regular N).symm) hr
  obtain ⟨z, hz, he⟩ := hreg
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp he.symm)
  rw [← hg]
  apply le_antisymm ?_ bot_le
  intro k hk
  apply Subgroup.mem_bot.mpr
  have hfix : (k * g) • z = (1 * g) • z := by
    rw [mul_smul, one_mul]
    exact MulAction.mem_stabilizer_iff.mp hk
  exact mul_right_cancel (smul_injective_at z hz hfix)

theorem regularProjection_eq_iff (N : Normalization) (a b : RegularOctagon N) :
    regularProjection N a = regularProjection N b ↔ triangleMap a.val = triangleMap b.val := by
  let f := (branchValuesᶜ).restrictPreimage (betaOct N)
  change regularBaseHomeomorph.symm (f a) = regularBaseHomeomorph.symm (f b) ↔ _
  constructor
  · intro h
    exact N.map.injective (congrArg Subtype.val (regularBaseHomeomorph.symm.injective h))
  · intro h
    apply congrArg regularBaseHomeomorph.symm
    exact Subtype.ext (congrArg N.map h)

/-- A point of an ordinary fiber gives all eight labels by the specified deck generator. -/
def fiberNumbering (N : Normalization) {x : U} (a : FiberOver N x) :
    ZMod 8 ≃ FiberOver N x :=
  Multiplicative.ofAdd.trans <| (zmodMulEquivOfGenerator q_generator q_card).toEquiv.trans <|
    Equiv.ofBijective (fun g => fiberDeck N g a)
      ⟨fun g k h => smul_injective_at a.val.val (regularDeck_stabilizer N a.val)
        (congrArg (fun b : FiberOver N x => b.val.val) h), by
        intro b
        have hab : regularProjection N b.val = regularProjection N a.val :=
          b.property.trans a.property.symm
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
          (triangleMap_eq_iff_orbit.mp ((regularProjection_eq_iff N _ _).mp hab))
        exact ⟨g, Subtype.ext (Subtype.ext hg)⟩⟩

theorem fiberNumbering_apply (N : Normalization) {x : U} (a : FiberOver N x) (k : ZMod 8) :
    fiberNumbering N a k = fiberDeck N
      (zmodMulEquivOfGenerator q_generator q_card (Multiplicative.ofAdd k)) a :=
  rfl

theorem fiberDeck_mul (N : Normalization) {x : U} (g k : DeckGroup) (a : FiberOver N x) :
    fiberDeck N (g * k) a = fiberDeck N g (fiberDeck N k a) := by
  apply Subtype.ext
  apply Subtype.ext
  exact mul_smul g k a.val.val

private theorem deckNumber_add_one (k : ZMod 8) :
    zmodMulEquivOfGenerator q_generator q_card (Multiplicative.ofAdd (k + 1)) =
      q r * zmodMulEquivOfGenerator q_generator q_card (Multiplicative.ofAdd k) := by
  rw [add_comm k 1, _root_.ofAdd_add (1 : ZMod 8) k, map_mul,
    zmodMulEquivOfGenerator_apply_ofAdd_one q_generator q_card]

/-- The chosen generator adds one in the numbering based at any ordinary point. -/
theorem fiberNumbering_rotation (N : Normalization) {x : U} (a : FiberOver N x) (k : ZMod 8) :
    fiberDeck N (q r) (fiberNumbering N a k) = fiberNumbering N a (k + 1) := by
  rw [fiberNumbering_apply N a k, fiberNumbering_apply N a (k + 1), deckNumber_add_one,
    fiberDeck_mul]

/-- The peripheral product uses the order of path composition from the curve-side calculation. -/
theorem monodromy_peripheral_product (N : Normalization) :
    monodromy N periphInf * monodromy N periph1 * monodromy N periph0 = 1 := by
  rw [← map_mul, ← map_mul, peripheral_product, map_one]

end Bolza.R2EOctagonBelyiSide.DeckMonodromy
