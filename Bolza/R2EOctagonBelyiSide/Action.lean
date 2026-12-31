/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators

/-! The actual orientation-preserving action in the Belyi coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Action

open Topology
open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators
open Bolza.R2AOctagonGenerators.MatrixBase (R H D)
open Bolza.R2AOctagonGenerators.MatrixRelations
open ThinPartUniformizingAction ThinPartEmbeddedCollar

/-- The effective rotation about the center from R2a. -/
def rotation : ℍ ≃ᵢ ℍ := nativeSL2 R

/-- The effective half-turn about the midpoint from R2a. -/
def halfTurn : ℍ ≃ᵢ ℍ := nativeSL2 H

/-- The effective orientation-preserving triangle subgroup in the given coordinates. -/
def triangleGroup : Subgroup (ℍ ≃ᵢ ℍ) :=
  Subgroup.closure ({rotation, halfTurn} : Set (ℍ ≃ᵢ ℍ))

/-- Use the literal arithmetic group from the R2 inclusion. -/
abbrev octagonGroup : Subgroup (ℍ ≃ᵢ ℍ) := nativeGroup BolzaQuaternionOrder.lambdaB

def r : triangleGroup := ⟨rotation, Subgroup.subset_closure (by simp)⟩

def h : triangleGroup := ⟨halfTurn, Subgroup.subset_closure (by simp)⟩

theorem r_pow_eight : r ^ 8 = 1 := by
  apply Subtype.ext
  change nativeSL2 R ^ 8 = 1
  rw [← map_pow, R_pow_eight, nativeSL2_neg_one]

theorem h_pow_two : h ^ 2 = 1 := by
  apply Subtype.ext
  change nativeSL2 H ^ 2 = 1
  rw [← map_pow, H_pow_two, nativeSL2_neg_one]

theorem generated : Subgroup.closure ({r, h} : Set triangleGroup) = ⊤ := by
  have he : triangleGroup.subtype ⁻¹' ({rotation, halfTurn} : Set (ℍ ≃ᵢ ℍ)) =
      ({r, h} : Set triangleGroup) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    change ((x : ℍ ≃ᵢ ℍ) = (r : ℍ ≃ᵢ ℍ) ∨ (x : ℍ ≃ᵢ ℍ) = (h : ℍ ≃ᵢ ℍ)) ↔ _
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  rw [← he]
  exact Subgroup.closure_preimage_eq_top ({rotation, halfTurn} : Set (ℍ ≃ᵢ ℍ))

/-- The generators of the arithmetic group are exactly the cyclic sides in the action. -/
theorem sides_map :
    (CyclicKernel.cyclicSides r h).map triangleGroup.subtype = octagonGroup := by
  change (Subgroup.closure (Set.range fun j : Fin 4 =>
    CyclicKernelBase.side r h (j.val : ℤ))).map triangleGroup.subtype =
    BolzaQuaternionOrder.lambdaB.map nativeSL2
  rw [lambdaB_eq_closure, MonoidHom.map_closure, MonoidHom.map_closure]
  congr 1
  have hd : nativeSL2 H * nativeSL2 R ^ 4 = nativeSL2 D := by
    rw [← map_pow, ← map_mul, H_mul_R_pow_four]
  have hside (j : Fin 4) :
      triangleGroup.subtype (CyclicKernelBase.side r h (j.val : ℤ)) =
        nativeSL2 ((R ^ j.val)⁻¹ * D * R ^ j.val) := by
    simp only [CyclicKernelBase.side, zpow_natCast, map_mul, map_inv, map_pow]
    change (nativeSL2 R ^ j.val)⁻¹ * (nativeSL2 H * nativeSL2 R ^ 4) *
      nativeSL2 R ^ j.val = (nativeSL2 R ^ j.val)⁻¹ * nativeSL2 D * nativeSL2 R ^ j.val
    rw [hd]
  simp only [← Set.range_comp', hside]

theorem octagon_le_triangle : octagonGroup ≤ triangleGroup := by
  rw [← sides_map]
  exact Subgroup.map_subtype_le (CyclicKernel.cyclicSides r h)

/-- The space of arithmetic octagon orbits. -/
abbrev XOct := Ambient octagonGroup

/-- The space of triangle orbits with its quotient topology. -/
abbrev TriangleQuotient := Ambient triangleGroup

abbrev pOct : ℍ → XOct := ambientProjection octagonGroup

abbrev pTriangle : ℍ → TriangleQuotient := ambientProjection triangleGroup

/-- The map induced by the inclusion of the two groups on the same upper half-plane. -/
def triangleMap : XOct → TriangleQuotient :=
  Quotient.lift pTriangle (by
    intro z w hzw
    obtain ⟨g, hg⟩ := hzw
    exact (ambientProjection_eq_iff triangleGroup z w).mpr
      ⟨⟨(g : ℍ ≃ᵢ ℍ), octagon_le_triangle g.property⟩, hg⟩)

@[simp] theorem triangleMap_pOct (z : ℍ) : triangleMap (pOct z) = pTriangle z := rfl

theorem pTriangle_isOpenQuotientMap : IsOpenQuotientMap pTriangle :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (ambientProjection_open triangleGroup)
    (isQuotientMap_quotient_mk' (s := ambientOrbit triangleGroup))

theorem triangleMap_continuous : Continuous triangleMap :=
  (isQuotientMap_quotient_mk' (s := ambientOrbit octagonGroup)).continuous_iff.mpr
    (ambientProjection_continuous triangleGroup)

theorem triangleMap_surjective : Function.Surjective triangleMap := by
  intro q
  exact ⟨pOct q.out, Quotient.out_eq q⟩

theorem triangleMap_open : IsOpenMap triangleMap := by
  intro U hU
  have he : triangleMap '' U = pTriangle '' (pOct ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hout : pOct q.out = q := Quotient.out_eq q
      refine ⟨q.out, ?_, ?_⟩
      · rw [Set.mem_preimage, hout]
        exact hq
      · exact (triangleMap_pOct q.out).symm.trans (congrArg triangleMap hout)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨pOct z, hz, triangleMap_pOct z⟩
  rw [he]
  exact ambientProjection_open triangleGroup _
    (hU.preimage (ambientProjection_continuous octagonGroup))

end Bolza.R2EOctagonBelyiSide.Action
