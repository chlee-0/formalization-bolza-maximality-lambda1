/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.NormNum

/-!
The octahedral quotient of the actual surface group has order 24. Its kernel
inside the orientation-preserving surface symmetry group is the central half-turn
of order two. This gives the index 48 directly from the pinned side words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryIndex

open scoped UpperHalfPlane MatrixGroups
open Bolza.BolzaQuaternionOrder (lambdaB)
open Bolza.R2AOctagonGenerators (lambdaB_eq_closure)
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup rotation)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
open ThinPartUniformizingAction (nativeSL2)
open TauCeti

local notation "X" => TriangleGroup.x 8 3 2
local notation "Y" => TriangleGroup.y 8 3 2
local notation "Z" => TriangleGroup.z 8 3 2
local notation "xO" => TriangleGroup.x 2 3 4
local notation "yO" => TriangleGroup.y 2 3 4
local notation "zO" => TriangleGroup.z 2 3 4

theorem reversed_relation {G : Type*} [Group G] {x y z : G}
    (h : z * y * x = 1) : x⁻¹ * y⁻¹ * z⁻¹ = 1 := by
  calc
    _ = (z * y * x)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = 1 := by rw [h, inv_one]

/-- Kill the fourth power of the order-eight generator. Reverse and invert
the generator list to use TauCeti's order `(2,3,4)` for the target. -/
def octahedralReduction : TriangleGroup 8 3 2 →* TriangleGroup 2 3 4 :=
  TriangleGroup.lift zO⁻¹ yO⁻¹ xO⁻¹
    (by rw [inv_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul, TriangleGroup.z_pow, one_pow, inv_one])
    (by rw [inv_pow, TriangleGroup.y_pow, inv_one])
    (by rw [inv_pow, TriangleGroup.x_pow, inv_one])
    (reversed_relation (TriangleGroup.z_mul_y_mul_x 2 3 4))

theorem reduction_X : octahedralReduction X = zO⁻¹ := by
  simp only [octahedralReduction, TriangleGroup.lift_x]

theorem reduction_Y : octahedralReduction Y = yO⁻¹ := by
  simp only [octahedralReduction, TriangleGroup.lift_y]

theorem reduction_Z : octahedralReduction Z = xO⁻¹ := by
  simp only [octahedralReduction, TriangleGroup.lift_z]

def nativeReduction : orientedGroup →* TriangleGroup 2 3 4 :=
  octahedralReduction.comp nativePresentation.symm.toMonoidHom

theorem nativeReduction_apply (g : TriangleGroup 8 3 2) :
    nativeReduction (nativePresentation g) = octahedralReduction g := by
  change octahedralReduction (nativePresentation.symm (nativePresentation g)) = _
  rw [nativePresentation.symm_apply_apply]

theorem nativeReduction_diameter : nativeReduction diameter = 1 := by
  simp only [diameter, map_pow, map_mul, nativeReduction_apply, reduction_Z, reduction_X,
    inv_pow, TriangleGroup.z_pow, inv_one, mul_one, TriangleGroup.x_pow]

theorem deck_le_reduction_ker : octagonDeck ≤ nativeReduction.ker := by
  let K := nativeReduction.ker.map orientedGroup.subtype
  suffices hK : octagonGroup ≤ K by
    intro g hg
    obtain ⟨a, ha, hval⟩ := hK hg
    exact (Subtype.ext hval : a = g) ▸ ha
  change lambdaB.map nativeSL2 ≤ K
  rw [lambdaB_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  let c := (nativePresentation X)⁻¹ ^ j.val
  refine ⟨c⁻¹ * diameter * c, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_inv, nativeReduction_diameter, mul_one,
      inv_mul_cancel]
  · change (((c : ℍ ≃ᵢ ℍ)⁻¹ * (diameter : ℍ ≃ᵢ ℍ)) * (c : ℍ ≃ᵢ ℍ)) = _
    have hc : (c : ℍ ≃ᵢ ℍ) = R2EOctagonBelyiSide.Action.rotation ^ j.val := by
      change ((nativePresentation X : orientedGroup) : ℍ ≃ᵢ ℍ)⁻¹ ^ j.val = _
      rw [nativePresentation_x, inv_inv]
    rw [hc, native_diameter, R2EOctagonBelyiSide.Action.rotation]
    simp only [map_pow, map_mul, map_inv]

/-- The reduction of the actual deck quotient to the octahedral group. -/
def reduceDeck : deckQuotient →* TriangleGroup 2 3 4 :=
  QuotientGroup.lift octagonDeck nativeReduction deck_le_reduction_ker

theorem reduceDeck_abstract (g : TriangleGroup 8 3 2) :
    reduceDeck (abstractProjection g) = octahedralReduction g := by
  change reduceDeck (deckProjection (nativePresentation g)) = _
  rw [reduceDeck, QuotientGroup.mk'_apply, QuotientGroup.lift_mk, nativeReduction_apply]

theorem reduceDeck_centralTurn : reduceDeck centralTurn = 1 := by
  rw [centralTurn, map_pow, reduceDeck_abstract, reduction_X, inv_pow, TriangleGroup.z_pow,
    inv_one]

abbrev reducedQuotient := deckQuotient ⧸ centralSubgroup

abbrev reducedProjection : deckQuotient →* reducedQuotient :=
  QuotientGroup.mk' centralSubgroup

abbrev liftProjection : TriangleGroup 8 3 2 →* reducedQuotient :=
  reducedProjection.comp abstractProjection

theorem liftProjection_surjective : Function.Surjective liftProjection :=
  (QuotientGroup.mk'_surjective centralSubgroup).comp abstractProjection_surjective

def reduceAgain : reducedQuotient →* TriangleGroup 2 3 4 :=
  QuotientGroup.lift centralSubgroup reduceDeck
    (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr reduceDeck_centralTurn))

theorem reduceAgain_abstract (g : TriangleGroup 8 3 2) :
    reduceAgain (liftProjection g) = octahedralReduction g := by
  change reduceAgain (reducedProjection (abstractProjection g)) = _
  rw [reduceAgain, QuotientGroup.mk'_apply, QuotientGroup.lift_mk, reduceDeck_abstract]

theorem liftProjection_X_four : liftProjection X ^ 4 = 1 := by
  change reducedProjection (abstractProjection X) ^ 4 = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := centralSubgroup) centralTurn).mpr
    (Subgroup.mem_zpowers centralTurn)

def reverseReduction : TriangleGroup 2 3 4 →* reducedQuotient :=
  TriangleGroup.lift (liftProjection Z)⁻¹ (liftProjection Y)⁻¹ (liftProjection X)⁻¹
    (by rw [inv_pow, ← map_pow, TriangleGroup.z_pow, map_one, inv_one])
    (by rw [inv_pow, ← map_pow, TriangleGroup.y_pow, map_one, inv_one])
    (by rw [inv_pow, liftProjection_X_four, inv_one])
    (by
      rw [← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul,
        reversed_relation (TriangleGroup.z_mul_y_mul_x 8 3 2), map_one])

theorem reduce_reverse :
    reduceAgain.comp reverseReduction = MonoidHom.id (TriangleGroup 2 3 4) := by
  apply TriangleGroup.hom_ext
  · change reduceAgain (reverseReduction xO) = xO
    simp only [reverseReduction, TriangleGroup.lift_x, map_inv, reduceAgain_abstract, reduction_Z,
      inv_inv]
  · change reduceAgain (reverseReduction yO) = yO
    simp only [reverseReduction, TriangleGroup.lift_y, map_inv, reduceAgain_abstract, reduction_Y,
      inv_inv]

theorem reverse_reduction_surjective : Function.Surjective reverseReduction := by
  have hf : reverseReduction.comp octahedralReduction = liftProjection := by
    apply TriangleGroup.hom_ext
    · change reverseReduction (octahedralReduction X) = liftProjection X
      simp only [reduction_X, map_inv, reverseReduction, TriangleGroup.lift_z, inv_inv]
    · change reverseReduction (octahedralReduction Y) = liftProjection Y
      simp only [reduction_Y, map_inv, reverseReduction, TriangleGroup.lift_y, inv_inv]
  intro g
  obtain ⟨w, hw⟩ := liftProjection_surjective g
  refine ⟨octahedralReduction w, ?_⟩
  change (reverseReduction.comp octahedralReduction) w = g
  rwa [hf]

/-- Dividing the deck quotient by the central involution gives the order-24
octahedral rotation group. -/
def reducedQuotientEquiv : reducedQuotient ≃* TriangleGroup 2 3 4 :=
  let hret : Function.LeftInverse reduceAgain reverseReduction := fun w =>
    congrArg (fun f : TriangleGroup 2 3 4 →* TriangleGroup 2 3 4 => f w) reduce_reverse
  (MulEquiv.ofBijective reverseReduction ⟨hret.injective, reverse_reduction_surjective⟩).symm

theorem deckQuotient_card : Nat.card deckQuotient = 48 := by
  have hQ : Nat.card reducedQuotient = 24 :=
    (Nat.card_congr reducedQuotientEquiv.toEquiv).trans TriangleGroup.natCard_two_three_four
  have h := centralSubgroup.card_mul_index
  change Nat.card centralSubgroup * Nat.card reducedQuotient = Nat.card deckQuotient at h
  rw [centralSubgroup_card, hQ] at h
  exact h.symm

theorem octagonDeck_index : octagonDeck.index = 48 := deckQuotient_card

end Bolza.SpectralTrace.BolzaTriangleGeometryIndex
