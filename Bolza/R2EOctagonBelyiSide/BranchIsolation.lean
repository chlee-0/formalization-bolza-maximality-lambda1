/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CayleyRotation
public import Bolza.R2EOctagonBelyiSide.Compact
public import Bolza.R2EOctagonBelyiSide.DeckComplex
public import Bolza.R2EOctagonBelyiSide.RegularCover
public import Bolza.R2EOctagonBelyiSide.TriangleProper
import Mathlib.Topology.DiscreteSubset

/-! Isolation and finiteness of the exceptional orbits of the actual triangle map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.BranchIsolation

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.CayleyRotation
open Bolza.R2EOctagonBelyiSide.Deck
open Bolza.R2EOctagonBelyiSide.DeckComplex
open Bolza.R2EOctagonBelyiSide.RegularCover
open Bolza.R2EOctagonBelyiSide.TriangleProper
open ThinPartCayleySchwarz (toDisk)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

theorem fixed_point_unique (g : triangleGroup) (hg : g ≠ 1) {z w : ℍ}
    (hz : (g : ℍ ≃ᵢ ℍ) z = z) (hw : (g : ℍ ≃ᵢ ℍ) w = w) : w = z := by
  obtain ⟨ζ, _, hζ⟩ := exists_cayley_multiplier (g : ℍ ≃ᵢ ℍ) (triangle_motion_analytic g) z hz
  have hζne : ζ ≠ 1 := by
    intro h
    apply hg
    apply Subtype.ext
    change (g : ℍ ≃ᵢ ℍ) = 1
    refine IsometryEquiv.ext fun v => toDisk_injective z ?_
    change toDisk z ((g : ℍ ≃ᵢ ℍ) v) = toDisk z v
    rw [hζ v, h, one_mul]
  have he : ζ * toDisk z w = 1 * toDisk z w := by
    rw [one_mul, ← hζ w, hw]
  have hc : toDisk z w = 0 := by
    by_contra hne
    exact hζne (mul_right_cancel₀ hne he)
  apply toDisk_injective z
  change toDisk z w = toDisk z z
  rw [hc]
  simp [toDisk]

theorem deck_fixed_lifts (d : DeckGroup) (w : ℍ) (hd : d • pOct w = pOct w) :
    ∃ g : triangleGroup, q g = d ∧ (g : ℍ ≃ᵢ ℍ) w = w := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective cyclicSides d
  rw [q_smul_pOct] at hd
  obtain ⟨a, ha⟩ := (ambientProjection_eq_iff octagonGroup _ _).mp hd
  let a' : triangleGroup := ⟨(a : ℍ ≃ᵢ ℍ), octagon_le_triangle a.property⟩
  have hq : q a' = 1 := (QuotientGroup.eq_one_iff _).mpr ((mem_sides_iff a').mpr a.property)
  exact ⟨a' * k, by rw [map_mul, hq, one_mul], ha⟩

theorem regularValues_pTriangle_iff (w : ℍ) :
    pTriangle w ∈ regularValues ↔
      ∀ g : triangleGroup, (g : ℍ ≃ᵢ ℍ) w = w → g = 1 := by
  constructor
  · rintro ⟨x, hx, he⟩ g hg
    have hwx : triangleMap (pOct w) = triangleMap x := (triangleMap_pOct w).trans he.symm
    obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.mp (triangleMap_eq_iff_orbit.mp hwx)
    have hg' : q g • pOct w = pOct w := by rw [q_smul_pOct, hg]
    have hqd : q g * d = d := by
      apply smul_injective_at x hx
      change (q g * d) • x = d • x
      rw [mul_smul, hd, hg']
    have hq : q g = q 1 := by
      rw [map_one]
      exact mul_right_cancel (hqd.trans (one_mul d).symm)
    exact stabilizer_injects w ((MulAction.mem_stabilizer_iff).mpr hg)
      (MulAction.stabilizer triangleGroup w).one_mem hq
  · intro h
    have hfree : MulAction.stabilizer DeckGroup (pOct w) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro d hd
      obtain ⟨g, hq, hg⟩ := deck_fixed_lifts d w (MulAction.mem_stabilizer_iff.mp hd)
      rw [h g hg, map_one] at hq
      exact Subgroup.mem_bot.mpr hq.symm
    exact ⟨pOct w, hfree, triangleMap_pOct w⟩

theorem exceptionalValues_discrete : IsDiscrete regularValuesᶜ := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro y hy
  obtain ⟨z, rfl⟩ := pTriangle_isOpenQuotientMap.surjective y
  obtain ⟨U, hU, hmeet⟩ := triangle_neighborhood z
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨pTriangle '' ball z ρ, pTriangle_isOpenQuotientMap.isOpenMap _ isOpen_ball, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hx⟩
    apply mem_singleton_iff.mpr
    by_contra he
    have hwz : w ≠ z := fun h => he (congrArg pTriangle h)
    apply hx
    refine (regularValues_pTriangle_iff w).mpr fun g hg => ?_
    by_contra hne
    have hgz : g • z = z := hmeet g ⟨w, ⟨w, hsub hw, hg⟩, hsub hw⟩
    exact hwz (fixed_point_unique g hne hgz hg)
  · intro hx
    rw [mem_singleton_iff.mp hx]
    exact ⟨⟨z, mem_ball_self hρ, rfl⟩, hy⟩

theorem exceptionalValues_finite : (regularValuesᶜ : Set TriangleQuotient).Finite :=
  regularValues_open.isClosed_compl.isCompact.finite exceptionalValues_discrete

end Bolza.R2EOctagonBelyiSide.BranchIsolation
