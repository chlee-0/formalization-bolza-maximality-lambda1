/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorDistance
public import Bolza.R2EOctagonBelyiSide.VertexCell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The sector lies in the actual nearest-center cell, including its sides. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorCell

open Set
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CenterCell (center_cell_eq)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq u_pos)
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u)
open Bolza.R2EOctagonBelyiSide.SectorDistance (horizontal_bound)
open Bolza.R2EOctagonBelyiSide.SectorVertices (vertex_horizontal vertex_modulusSq)
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open Bolza.R2EOctagonBelyiSide.VertexCell
open ThinPartNativeDirichlet (cell center_mem)
open ThinPartNativeHalfspaces (coordinates cut distance_le_iff_cut distance_eq_iff_cut)

local notation "O" => Points.center
local notation "V'" => ((h : ℍ ≃ᵢ ℍ) vertex)

theorem side_span_pos : 0 < u ^ 2 - 1 := by
  apply sub_pos.mpr
  simpa only [one_pow] using (sq_lt_sq₀ zero_le_one u_pos.le).mpr one_lt_u

theorem coordinates_eq (x : ℍ) : coordinates x = (x.re, modulusSq x) :=
  Prod.ext rfl (modulusSq_eq x).symm

theorem vertex_coordinates : coordinates vertex = (vertex.re, u ^ 2) := by
  rw [coordinates_eq, vertex_modulusSq]

theorem pairedVertex_coordinates : coordinates V' = (-vertex.re, u ^ 2) := by
  have hs : Complex.normSq (vertex : ℂ) = u ^ 2 := vertex_modulusSq
  obtain ⟨hre, him⟩ := halfTurn_side_coordinates vertex hs
  rw [coordinates_eq, hre, ← vertex_modulusSq, modulusSq_eq V', modulusSq_eq vertex,
    hre, him, neg_sq]

/-- The affine halfspace cut at a sector point, with the barycentric
denominator cleared. All three coefficients are nonnegative in the sector. -/
theorem cut_sector_affine (w z : ℍ) :
    2 * (u ^ 2 - 1) * cut O w (coordinates z) =
      2 * (u ^ 2 - modulusSq z) * cut O w (coordinates O) +
      (modulusSq z - 1 - a * (2 * z.re)) * cut O w (coordinates vertex) +
      (modulusSq z - 1 + a * (2 * z.re)) * cut O w (coordinates V') := by
  have hO : coordinates O = (0, 1) := by
    simp [coordinates, Points.center, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  rw [coordinates_eq z, hO, vertex_coordinates, pairedVertex_coordinates]
  simp only [cut, Points.center, UpperHalfPlane.I_im, UpperHalfPlane.I_re]
  linear_combination (4 * w.re * z.re) * vertex_horizontal

private theorem sector_side_weights {z : ℍ} (hz : z ∈ doubledSector) :
    0 ≤ modulusSq z - 1 - a * (2 * z.re) ∧ 0 ≤ modulusSq z - 1 + a * (2 * z.re) := by
  obtain ⟨hl, hr⟩ := abs_le.mp (horizontal_bound hz)
  exact ⟨sub_nonneg.mpr hr, by linarith only [hl]⟩

theorem sector_subset_cell : doubledSector ⊆ cell octagonGroup O := by
  intro z hz g
  let w := (g : ℍ ≃ᵢ ℍ) O
  have hO := (distance_le_iff_cut O O w).mp ((center_mem octagonGroup O) g)
  have hV := (distance_le_iff_cut vertex O w).mp (vertex_mem_cell g)
  have hP := (distance_le_iff_cut V' O w).mp (pairedVertex_mem_cell g)
  obtain ⟨hL, hR⟩ := sector_side_weights hz
  have hcap : 0 ≤ 2 * (u ^ 2 - modulusSq z) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hz.2)
  have hcut : 2 * (u ^ 2 - 1) * cut O w (coordinates z) ≤ 0 := by
    rw [cut_sector_affine]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcap hO)
      (mul_nonpos_of_nonneg_of_nonpos hL hV)) (mul_nonpos_of_nonneg_of_nonpos hR hP)
  exact (distance_le_iff_cut z O w).mpr
    (nonpos_of_mul_nonpos_right hcut (mul_pos (by norm_num : (0 : ℝ) < 2) side_span_pos))

theorem center_fixed_of_inner_tie {z : ℍ} (hz : z ∈ doubledSector) (hzcap : modulusSq z < u ^ 2)
    (g : triangleGroup) (he : dist z O = dist z ((g : ℍ ≃ᵢ ℍ) O)) :
    (g : ℍ ≃ᵢ ℍ) O = O := by
  let w := (g : ℍ ≃ᵢ ℍ) O
  have hVcell : vertex ∈ cell triangleGroup O := by
    rw [← center_cell_eq]
    exact vertex_mem_cell
  have hPcell : V' ∈ cell triangleGroup O := by
    rw [← center_cell_eq]
    exact pairedVertex_mem_cell
  have hV := (distance_le_iff_cut vertex O w).mp (hVcell g)
  have hP := (distance_le_iff_cut V' O w).mp (hPcell g)
  have hO := (distance_le_iff_cut O O w).mp ((center_mem triangleGroup O) g)
  have hTie := (distance_eq_iff_cut z O w).mp he
  have haff := cut_sector_affine w z
  rw [hTie, mul_zero] at haff
  by_contra hn
  have hne : cut O w (coordinates O) ≠ 0 := by
    intro h
    have hh := (distance_eq_iff_cut O O w).mpr h
    rw [dist_self, eq_comm, dist_eq_zero] at hh
    exact hn hh.symm
  have hstrict := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sub_pos.mpr hzcap)) (lt_of_le_of_ne hO hne)
  obtain ⟨hL, hR⟩ := sector_side_weights hz
  have hneg := add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos hstrict
    (mul_nonpos_of_nonneg_of_nonpos hL hV)) (mul_nonpos_of_nonneg_of_nonpos hR hP)
  exact (ne_of_lt hneg) haff.symm

end Bolza.R2EOctagonBelyiSide.SectorCell
