/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorOrbit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The only competing center along the open outer arc is its paired center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.OuterArc

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CenterCell (center_cell_eq)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq vertical_re vertical_im)
open Bolza.R2EOctagonBelyiSide.MarkedStabilizers (center_stabilizer)
open Bolza.R2EOctagonBelyiSide.MidpointGeometry (halfTurn_center)
open Bolza.R2EOctagonBelyiSide.SectorCell
open Bolza.R2EOctagonBelyiSide.SectorOrbit (sector_orbit_distances)
open Bolza.R2EOctagonBelyiSide.SectorVertices (vertex_horizontal)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open Bolza.R2EOctagonBelyiSide.VertexCell (vertex_mem_cell pairedVertex_mem_cell)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open ThinPartNativeDirichlet (cell)
open ThinPartNativeHalfspaces (cut coordinates distance_le_iff_cut distance_eq_iff_cut)

local notation "O" => Points.center
local notation "V'" => ((h : ℍ ≃ᵢ ℍ) vertex)

private theorem centers_of_vertex_ties {w : ℍ}
    (hv : cut O w (coordinates vertex) = 0) (hp : cut O w (coordinates V') = 0) :
    w = O ∨ w = (h : ℍ ≃ᵢ ℍ) O := by
  rw [vertex_coordinates] at hv
  rw [pairedVertex_coordinates] at hp
  simp only [cut, Points.center, UpperHalfPlane.I_im, UpperHalfPlane.I_re] at hv hp
  have hZ : (4 : ℝ) * w.re * vertex.re = 0 := by linear_combination hv - hp
  have hv0 : vertex.re ≠ 0 := by
    intro he
    have hL := vertex_horizontal
    rw [he, mul_zero, mul_zero] at hL
    linarith only [hL, side_span_pos]
  have hre : w.re = 0 := by
    have hw := (mul_eq_zero.mp hZ).resolve_right hv0
    exact (mul_eq_zero.mp hw).resolve_left (by norm_num)
  rw [hre] at hv
  have hpoly : (w.im - 1) * (u ^ 2 - w.im) = 0 := by linear_combination hv
  rcases mul_eq_zero.mp hpoly with h0 | hu
  · exact Or.inl (UpperHalfPlane.ext_re_im (hre.trans UpperHalfPlane.I_re.symm)
      ((sub_eq_zero.mp h0).trans UpperHalfPlane.I_im.symm))
  · have hh : (h : ℍ ≃ᵢ ℍ) O = _ := halfTurn_center
    apply Or.inr
    apply UpperHalfPlane.ext_re_im
    · rw [hh, vertical_re]
      exact hre
    · rw [hh, vertical_im]
      exact (sub_eq_zero.mp hu).symm

theorem centers_of_outer_tie {z : ℍ} (hmod : modulusSq z = u ^ 2)
    (hstrict : |a * (2 * z.re)| < u ^ 2 - 1) (g : triangleGroup)
    (he : dist z O = dist z ((g : ℍ ≃ᵢ ℍ) O)) :
    (g : ℍ ≃ᵢ ℍ) O = O ∨ (g : ℍ ≃ᵢ ℍ) O = (h : ℍ ≃ᵢ ℍ) O := by
  let w := (g : ℍ ≃ᵢ ℍ) O
  have hzV : vertex ∈ cell triangleGroup O := by rw [← center_cell_eq]; exact vertex_mem_cell
  have hzP : V' ∈ cell triangleGroup O := by rw [← center_cell_eq]; exact pairedVertex_mem_cell
  have hV := (distance_le_iff_cut vertex O w).mp (hzV g)
  have hP := (distance_le_iff_cut V' O w).mp (hzP g)
  have hTie := (distance_eq_iff_cut z O w).mp he
  have haff := cut_sector_affine w z
  rw [hTie, mul_zero, hmod, sub_self, mul_zero, zero_mul, zero_add] at haff
  obtain ⟨hl, hr⟩ := abs_lt.mp hstrict
  have hB : 0 < u ^ 2 - 1 - a * (2 * z.re) := sub_pos.mpr hr
  have hC : 0 < u ^ 2 - 1 + a * (2 * z.re) := by linarith only [hl]
  have hV0 : cut O w (coordinates vertex) = 0 := by
    by_contra hn
    have hneg := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hB (lt_of_le_of_ne hV hn))
      (mul_nonpos_of_nonneg_of_nonpos hC.le hP)
    exact (ne_of_lt hneg) haff.symm
  rw [hV0, mul_zero, zero_add] at haff
  have hP0 := (mul_eq_zero.mp haff.symm).resolve_left hC.ne'
  exact centers_of_vertex_ties hV0 hP0

theorem outerArc_orbit_iff {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (hmod : modulusSq z = u ^ 2) (hstrict : |a * (2 * z.re)| < u ^ 2 - 1) :
    pTriangle z = pTriangle w ↔
      (∃ n : ℤ, ((↑(r ^ n) : ℍ ≃ᵢ ℍ) z) = w) ∨
      ∃ n : ℤ, ((↑(r ^ n) : ℍ ≃ᵢ ℍ) ((h : ℍ ≃ᵢ ℍ) z)) = w := by
  constructor
  · intro he
    obtain ⟨g, hgw⟩ := (ambientProjection_eq_iff triangleGroup z w).mp he
    rcases centers_of_outer_tie hmod hstrict g⁻¹ (sector_orbit_distances hz hw g hgw) with h0 | hh
    · have hfix : g⁻¹ • O = O := h0
      have hg : g ∈ MulAction.stabilizer triangleGroup O :=
        MulAction.mem_stabilizer_iff.mpr (inv_smul_eq_iff.mp hfix).symm
      rw [center_stabilizer] at hg
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact Or.inl ⟨n, by rw [hn]; exact hgw⟩
    · have hfix : g⁻¹ • O = h • O := hh
      have hgh : g * h ∈ MulAction.stabilizer triangleGroup O := by
        apply MulAction.mem_stabilizer_iff.mpr
        rw [mul_smul, ← hfix, smul_inv_smul]
      rw [center_stabilizer] at hgh
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hgh
      refine Or.inr ⟨n, ?_⟩
      rw [hn]
      change ((g * h) * h) • z = w
      rw [mul_assoc, ← pow_two, h_pow_two, mul_one]
      exact hgw
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact (ambientProjection_eq_iff triangleGroup z w).mpr ⟨r ^ n, hn⟩
    · exact (ambientProjection_eq_iff triangleGroup z w).mpr ⟨r ^ n * h, hn⟩

end Bolza.R2EOctagonBelyiSide.OuterArc
