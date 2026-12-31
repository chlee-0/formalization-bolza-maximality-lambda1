/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CenterCell
public import Bolza.R2EOctagonBelyiSide.ConeInvolution
public import Bolza.R2EOctagonBelyiSide.SectorVertices
public import Bolza.R2EOctagonBelyiSide.VertexDisplacement
import Mathlib.Tactic.NormNum

/-! Both outside vertices belong to the actual nearest-center cell. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.VertexCell

open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.BranchIsolation (fixed_point_unique)
open Bolza.R2EOctagonBelyiSide.CenterCell (center_cell_preserved)
open Bolza.R2EOctagonBelyiSide.Character
open Bolza.R2EOctagonBelyiSide.ConeInvolution (q_r_pow_ne_one)
open Bolza.R2EOctagonBelyiSide.Points (center rotation_center r_pow_center)
open Bolza.R2EOctagonBelyiSide.SectorVertices (vertex_ne_center center_vertex_dist_lt_systole)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex product_vertex)
open Bolza.R2EOctagonBelyiSide.VertexDisplacement
open ThinPartNativeDirichlet (cell)
open WPNativeBolzaEvaluation (systole)

private theorem q_product_eq :
    q (r * h) = q (r ^ (5 : ℕ)) := by
  rw [map_mul, q_halfTurn, map_pow, pow_succ' (q r) 4]

private theorem product_ne_one : r * h ≠ 1 := by
  intro h1
  apply q_r_pow_ne_one (n := 5) (by norm_num) (by norm_num)
  rw [← map_pow q, ← q_product_eq, h1, map_one]

private theorem native_center_ne_vertex (k : octagonGroup) : (k : ℍ ≃ᵢ ℍ) center ≠ vertex := by
  intro he
  by_cases hk : k = 1
  · apply vertex_ne_center
    simpa only [hk, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using he.symm
  · have hlow := BolzaQuaternionOrder.bolza_displacement k hk center
    rw [he] at hlow
    exact (not_le_of_gt center_vertex_dist_lt_systole) hlow

private theorem native_vertex_rotation_at_center_orbit (k : octagonGroup) :
    ∃ g : octagonGroup, (g : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) center) =
      (↑(r * h) : ℍ ≃ᵢ ℍ) ((k : ℍ ≃ᵢ ℍ) center) := by
  let k' : triangleGroup := ⟨↑k, octagon_le_triangle k.property⟩
  have hk : q k' = 1 := (QuotientGroup.eq_one_iff _).mpr ((mem_sides_iff _).mpr k.property)
  let m : triangleGroup := (r * h) * k' * (r ^ (5 : ℕ))⁻¹ * k'⁻¹
  have hm : q m = 1 := by
    simp only [m, map_mul, map_inv, hk, ← q_product_eq, inv_one, mul_one, mul_inv_cancel]
  let g : octagonGroup := ⟨↑m, (mem_sides_iff _).mp ((QuotientGroup.eq_one_iff _).mp hm)⟩
  have hfix : (r ^ (5 : ℕ) : triangleGroup) • center = center := r_pow_center 5
  have hinv : ((r ^ (5 : ℕ))⁻¹ : triangleGroup) • center = center :=
    inv_smul_eq_iff.mpr hfix.symm
  refine ⟨g, ?_⟩
  change ((r * h) * k' * (r ^ (5 : ℕ))⁻¹ * k'⁻¹) • (k' • center) = (r * h) • (k' • center)
  rw [mul_smul, inv_smul_smul, mul_smul, hinv, mul_smul]

theorem vertex_mem_cell : vertex ∈ cell octagonGroup center := by
  intro k
  let w := (k : ℍ ≃ᵢ ℍ) center
  change dist vertex center ≤ dist vertex w
  by_contra! hcloser
  have hcloser' : dist w vertex < dist center vertex := by simpa only [dist_comm] using hcloser
  have hsmall : dist w ((↑(r * h) : ℍ ≃ᵢ ℍ) w) < systole :=
    (vertex_displacement_lt hcloser').trans_eq center_product_displacement
  obtain ⟨g, hg⟩ := native_vertex_rotation_at_center_orbit k
  change (g : ℍ ≃ᵢ ℍ) w = (↑(r * h) : ℍ ≃ᵢ ℍ) w at hg
  have hg1 : g ≠ 1 := by
    intro he
    have hfix : ((↑(r * h) : ℍ ≃ᵢ ℍ) w) = w := by
      simpa only [he, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hg.symm
    exact native_center_ne_vertex k (fixed_point_unique (r * h) product_ne_one product_vertex hfix)
  have hsep := BolzaQuaternionOrder.bolza_displacement g hg1 w
  rw [hg] at hsep
  exact (not_le_of_gt hsmall) hsep

theorem pairedVertex_mem_cell : (h : ℍ ≃ᵢ ℍ) vertex ∈ cell octagonGroup center := by
  have hfix : r • center = center := rotation_center
  have hr : (↑(r⁻¹) : ℍ ≃ᵢ ℍ) center = center := inv_smul_eq_iff.mpr hfix.symm
  have he : (h : ℍ ≃ᵢ ℍ) vertex = (↑(r⁻¹) : ℍ ≃ᵢ ℍ) vertex := by
    change h • vertex = r⁻¹ • vertex
    apply (eq_inv_smul_iff).mpr
    change (r * h) • vertex = vertex
    exact product_vertex
  rw [he]
  exact center_cell_preserved r⁻¹ hr vertex_mem_cell

end Bolza.R2EOctagonBelyiSide.VertexCell
