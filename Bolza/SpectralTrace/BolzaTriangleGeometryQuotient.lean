/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
The quotient of the actual oriented triangle group by the four arithmetic
side pairings. The central involution is the fourth power of the octagon
rotation. Killing it gives the octahedral triangle group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryQuotient

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators (lambdaB_eq_closure)
open Bolza.R2AOctagonGenerators.MatrixBase (D)
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup rotation r_pow_eight)
open Bolza.R2EOctagonBelyiSide.Points (center rotation_pow_four_ne_one r_pow_center)
open Bolza.R2EOctagonBelyiSide.OctagonTopology (octagon_free)
open Bolza.SpectralTrace.BolzaTriangleGeometryBase (edgeMotion)
open Bolza.SpectralTrace.BolzaTriangleGeometryNormalizer
open Bolza.SpectralTrace.BolzaTriangleGeometryPresentation
open ThinPartUniformizingAction (nativeSL2)
open TauCeti

abbrev octagonDeck : Subgroup orientedGroup := octagonGroup.subgroupOf orientedGroup

instance octagonDeck_normal : octagonDeck.Normal := octagon_normal_in_orientedGroup

abbrev deckQuotient := orientedGroup ⧸ octagonDeck

abbrev deckProjection : orientedGroup →* deckQuotient := QuotientGroup.mk' octagonDeck

abbrev abstractProjection : TriangleGroup 8 3 2 →* deckQuotient :=
  deckProjection.comp nativePresentation.toMonoidHom

theorem abstractProjection_surjective : Function.Surjective abstractProjection :=
  (QuotientGroup.mk'_surjective octagonDeck).comp nativePresentation.surjective

def centralTurn : deckQuotient := abstractProjection (TriangleGroup.x 8 3 2) ^ 4

theorem centralTurn_sq : centralTurn ^ 2 = 1 := by
  rw [centralTurn, ← pow_mul]
  change abstractProjection (TriangleGroup.x 8 3 2) ^ 8 = 1
  rw [← map_pow, TriangleGroup.x_pow, map_one]

theorem native_x_four :
    ((nativePresentation (TriangleGroup.x 8 3 2) ^ 4 : orientedGroup) : ℍ ≃ᵢ ℍ) =
      R2EOctagonBelyiSide.Action.rotation ^ 4 := by
  rw [Subgroup.coe_pow, nativePresentation_x, inv_pow]
  have hR : R2EOctagonBelyiSide.Action.rotation ^ 8 = 1 :=
    congrArg (fun k : Bolza.R2EOctagonBelyiSide.Action.triangleGroup => (k : ℍ ≃ᵢ ℍ)) r_pow_eight
  have hs : R2EOctagonBelyiSide.Action.rotation ^ 4 * R2EOctagonBelyiSide.Action.rotation ^ 4 = 1 := (pow_add R2EOctagonBelyiSide.Action.rotation 4 4).symm.trans hR
  exact (eq_inv_of_mul_eq_one_right hs).symm

theorem centralTurn_ne_one : centralTurn ≠ 1 := by
  intro h
  have hm := (QuotientGroup.eq_one_iff (N := octagonDeck)
    (nativePresentation (TriangleGroup.x 8 3 2) ^ 4)).mp (by
      change deckProjection (nativePresentation (TriangleGroup.x 8 3 2) ^ 4) = 1
      rw [map_pow]
      exact h)
  change ((nativePresentation (TriangleGroup.x 8 3 2) ^ 4 : orientedGroup) : ℍ ≃ᵢ ℍ) ∈
    octagonGroup at hm
  rw [native_x_four] at hm
  have hp : (R2EOctagonBelyiSide.Action.rotation ^ 4) center = center := r_pow_center 4
  have he := octagon_free ⟨R2EOctagonBelyiSide.Action.rotation ^ 4, hm⟩ center hp
  exact rotation_pow_four_ne_one (congrArg Subtype.val he)

def diameter : orientedGroup :=
  (nativePresentation (TriangleGroup.z 8 3 2) *
    nativePresentation (TriangleGroup.x 8 3 2) ^ 4) ^ 2

theorem native_diameter : (diameter : ℍ ≃ᵢ ℍ) = nativeSL2 D := by
  change ((nativePresentation (TriangleGroup.z 8 3 2) : ℍ ≃ᵢ ℍ) *
    ((nativePresentation (TriangleGroup.x 8 3 2) ^ 4 : orientedGroup) : ℍ ≃ᵢ ℍ)) ^ 2 = _
  rw [nativePresentation_z, native_x_four, edgeMotion, R2EOctagonBelyiSide.Action.rotation, ← map_pow, ← map_mul,
    ← map_pow, twice_edge_diameter]

private theorem diameter_mem : diameter ∈ octagonDeck := by
  change (diameter : ℍ ≃ᵢ ℍ) ∈ octagonGroup
  rw [native_diameter]
  exact ⟨D, by
    rw [lambdaB_eq_closure]
    exact Subgroup.subset_closure ⟨(0 : Fin 4), by simp⟩, rfl⟩

private theorem z_mul_centralTurn_sq :
    (abstractProjection (TriangleGroup.z 8 3 2) * centralTurn) ^ 2 = 1 := by
  have h : deckProjection diameter = 1 :=
    (QuotientGroup.eq_one_iff (N := octagonDeck) diameter).mpr diameter_mem
  simpa only [diameter, centralTurn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_pow, map_mul] using h

private theorem commute_z_centralTurn :
    Commute (abstractProjection (TriangleGroup.z 8 3 2)) centralTurn := by
  let q := abstractProjection (TriangleGroup.z 8 3 2)
  have hq : q * q = 1 := by rw [← pow_two, ← map_pow]; simp [q]
  have hc : centralTurn * centralTurn = 1 := by rw [← pow_two, centralTurn_sq]
  have hqc : (q * centralTurn) * (q * centralTurn) = 1 := by
    rw [← pow_two]
    exact z_mul_centralTurn_sq
  show q * centralTurn = centralTurn * q
  calc
    q * centralTurn = (q * centralTurn)⁻¹ := eq_inv_of_mul_eq_one_right hqc
    _ = centralTurn * q := by
      rw [mul_inv_rev, ← eq_inv_of_mul_eq_one_right hc, ← eq_inv_of_mul_eq_one_right hq]

private theorem inv_z_mul_inv_x :
    (TriangleGroup.z 8 3 2)⁻¹ * (TriangleGroup.x 8 3 2)⁻¹ =
      TriangleGroup.y 8 3 2 := by
  have h := TriangleGroup.z_mul_y_mul_x 8 3 2
  calc
    (TriangleGroup.z 8 3 2)⁻¹ * (TriangleGroup.x 8 3 2)⁻¹ =
        (TriangleGroup.z 8 3 2)⁻¹ * 1 * (TriangleGroup.x 8 3 2)⁻¹ := by rw [mul_one]
    _ = TriangleGroup.y 8 3 2 := by rw [← h]; group

theorem centralTurn_mem_center : centralTurn ∈ Subgroup.center deckQuotient := by
  let conj := (MulAut.conj centralTurn).toMonoidHom
  have hx : Commute (abstractProjection (TriangleGroup.x 8 3 2)) centralTurn :=
    (Commute.refl _).pow_right 4
  have hy : Commute (abstractProjection (TriangleGroup.y 8 3 2)) centralTurn := by
    rw [← inv_z_mul_inv_x, map_mul, map_inv, map_inv]
    exact commute_z_centralTurn.inv_left.mul_left hx.inv_left
  have he : conj.comp abstractProjection = abstractProjection := by
    apply TriangleGroup.hom_ext
    · change centralTurn * abstractProjection (TriangleGroup.x 8 3 2) * centralTurn⁻¹ = _
      rw [← hx.eq, mul_assoc, mul_inv_cancel, mul_one]
    · change centralTurn * abstractProjection (TriangleGroup.y 8 3 2) * centralTurn⁻¹ = _
      rw [← hy.eq, mul_assoc, mul_inv_cancel, mul_one]
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨w, rfl⟩ := abstractProjection_surjective g
  have hw := congrArg (fun f : TriangleGroup 8 3 2 →* deckQuotient => f w) he
  change centralTurn * abstractProjection w * centralTurn⁻¹ = abstractProjection w at hw
  exact (eq_mul_inv_iff_mul_eq.mp hw.symm)

abbrev centralSubgroup : Subgroup deckQuotient := Subgroup.zpowers centralTurn

instance centralSubgroup_normal : centralSubgroup.Normal :=
  centralSubgroup.normal_of_le_center (Subgroup.zpowers_le.mpr centralTurn_mem_center)

theorem centralSubgroup_card : Nat.card centralSubgroup = 2 := by
  have ho : orderOf centralTurn = 2 := by
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime centralTurn_sq centralTurn_ne_one
  rw [Nat.card_zpowers, ho]

end Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
