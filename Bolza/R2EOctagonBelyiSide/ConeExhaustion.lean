/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.ConeInvolution
public import Bolza.R2EOctagonBelyiSide.SectorDistance
public import Bolza.R2EOctagonBelyiSide.SectorVertices
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The three marked orbits exhaust the nonregular values of the triangle map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.ConeExhaustion

open Set
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.BranchIsolation (fixed_point_unique)
open Bolza.R2EOctagonBelyiSide.ConeInvolution
open Bolza.R2EOctagonBelyiSide.Points (rotation_center halfTurn_midpoint)
open Bolza.R2EOctagonBelyiSide.RegularCover (regularValues)
open Bolza.R2EOctagonBelyiSide.SectorDistance
open Bolza.R2EOctagonBelyiSide.SectorVertices
open Bolza.R2EOctagonBelyiSide.TriangleSector
open Bolza.R2EOctagonBelyiSide.Vertex (vertex product_vertex)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open WPNativeBolzaEvaluation (systole)

theorem point_eq_center {z : ℍ} (hz : z ∈ doubledSector) (hm : modulusSq z = 1) :
    z = Points.center := by
  have hx : |2 * z.re| ≤ (Real.sqrt 2 - 1) * (modulusSq z - 1) := hz.1
  rw [hm, sub_self, mul_zero] at hx
  have hre : 2 * z.re = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  apply point_eq_of_modulusSq_re
  · rw [hm]
    change 1 = Complex.normSq Complex.I
    simp
  · change z.re = 0
    linarith only [hre]

private theorem halfTurn_separation (z : ℍ) :
    dist z ((h : ℍ ≃ᵢ ℍ) z) ≤ 2 * dist z Points.midpoint := by
  have hfix : (h : ℍ ≃ᵢ ℍ) Points.midpoint = Points.midpoint := halfTurn_midpoint
  have hmid : dist Points.midpoint ((h : ℍ ≃ᵢ ℍ) z) = dist z Points.midpoint := by
    calc
      _ = dist ((h : ℍ ≃ᵢ ℍ) Points.midpoint) ((h : ℍ ≃ᵢ ℍ) z) := by rw [hfix]
      _ = dist Points.midpoint z := (h : ℍ ≃ᵢ ℍ).dist_eq _ _
      _ = _ := dist_comm _ _
  calc
    _ ≤ dist z Points.midpoint + dist Points.midpoint ((h : ℍ ≃ᵢ ℍ) z) :=
      dist_triangle _ _ _
    _ = _ := by rw [hmid]; ring

theorem exceptional_sector {z : ℍ} (hz : z ∈ doubledSector) (he : pTriangle z ∈ regularValuesᶜ) :
    z = Points.center ∨ z = Points.midpoint ∨ z = vertex ∨ z = (h : ℍ ≃ᵢ ℍ) vertex := by
  obtain ⟨k, hq, hk⟩ := exceptional_has_halfTurn_lift he
  have hn : k * h⁻¹ ∈ cyclicSides := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (k * h⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  let g : octagonGroup := ⟨↑(k * h⁻¹), (mem_sides_iff _).mp hn⟩
  have hg : (g : ℍ ≃ᵢ ℍ) ((h : ℍ ≃ᵢ ℍ) z) = z := by
    change ((k * h⁻¹) * h) • z = z
    rw [mul_assoc, inv_mul_cancel, mul_one]
    exact hk
  by_cases hg1 : g = 1
  · have hf : (h : ℍ ≃ᵢ ℍ) z = z := by
      simpa only [hg1, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hg
    have hn1 : h ≠ 1 := fun hh => q_h_ne_one (by rw [hh, map_one])
    exact Or.inr (Or.inl (fixed_point_unique h hn1 halfTurn_midpoint hf))
  · have hlow := BolzaQuaternionOrder.bolza_displacement g hg1 ((h : ℍ ≃ᵢ ℍ) z)
    rw [hg, dist_comm] at hlow
    have hd := hlow.trans (halfTurn_separation z)
    rw [systole_eq_twice_midpoint] at hd
    have hdist : dist z Points.midpoint = dist Points.center Points.midpoint :=
      le_antisymm (midpoint_distance_bound hz) (by linarith only [hd])
    rcases midpoint_distance_eq_boundary hz hdist with ho | ⟨hmod, hline⟩
    · exact Or.inl (point_eq_center hz ho)
    · exact Or.inr (Or.inr (side_endpoints hmod hline))

/-- There are exactly the marked center, midpoint and vertex values where the deck orbit is nonfree. -/
theorem exceptionalValues_eq_marked :
    regularValuesᶜ = {pTriangle Points.center, pTriangle Points.midpoint, pTriangle vertex} := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, he⟩ := doubledSector_surjects (show y ∈ (univ : Set TriangleQuotient) from trivial)
    rw [← he] at hy ⊢
    rcases exceptional_sector hz hy with ho | hm | hv | hhv
    · simp [ho]
    · simp [hm]
    · simp [hv]
    · have hf : pTriangle vertex = pTriangle z :=
        (ambientProjection_eq_iff triangleGroup vertex z).mpr ⟨h, hhv.symm⟩
      simp [← hf]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · apply exceptional_of_fixed r rotation_center
      simpa only [pow_one] using q_r_pow_ne_one (n := 1) (by norm_num) (by norm_num)
    · exact exceptional_of_fixed h halfTurn_midpoint q_h_ne_one
    · apply exceptional_of_fixed (r * h) product_vertex
      have hh : q (r * h) = q r ^ (5 : ℕ) := by rw [map_mul, q_halfTurn, pow_succ' (q r) 4]
      rw [hh]
      exact q_r_pow_ne_one (by norm_num) (by norm_num)

end Bolza.R2EOctagonBelyiSide.ConeExhaustion
