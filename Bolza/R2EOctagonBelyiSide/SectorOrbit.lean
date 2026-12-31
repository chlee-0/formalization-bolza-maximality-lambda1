/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorCell

/-! Below the outside arc, all identifications come from turns about the center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorOrbit

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CenterCell (center_cell_eq)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open Bolza.R2EOctagonBelyiSide.MarkedStabilizers (center_stabilizer)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.R2EOctagonBelyiSide.SectorCell
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open ThinPartNativeDirichlet (cell)

theorem sector_orbit_distances {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (g : triangleGroup) (hgw : (g : ℍ ≃ᵢ ℍ) z = w) :
    dist z center = dist z ((↑(g⁻¹) : ℍ ≃ᵢ ℍ) center) := by
  have hz' : z ∈ cell triangleGroup center := by
    rw [← center_cell_eq]
    exact sector_subset_cell hz
  have hw' : w ∈ cell triangleGroup center := by
    rw [← center_cell_eq]
    exact sector_subset_cell hw
  refine le_antisymm (hz' g⁻¹) ?_
  let k := (g : ℍ ≃ᵢ ℍ)
  change dist z (k⁻¹ center) ≤ dist z center
  have hd (v : ℍ) : dist w (k v) = dist z v := by
    change k z = w at hgw
    rw [← hgw, k.dist_eq]
  have he := hw' g
  change dist w center ≤ dist w (k center) at he
  have hL := hd (k⁻¹ center)
  rw [IsometryEquiv.apply_inv_self] at hL
  rwa [← hL, ← hd center]

theorem innerSector_orbit_iff {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (hinner : modulusSq z < u ^ 2) :
    pTriangle z = pTriangle w ↔
      ∃ n : ℤ, ((↑(r ^ n) : ℍ ≃ᵢ ℍ) z) = w := by
  constructor
  · intro he
    obtain ⟨g, hgw⟩ := (ambientProjection_eq_iff triangleGroup z w).mp he
    have hfix : g⁻¹ • center = center :=
      center_fixed_of_inner_tie hz hinner g⁻¹ (sector_orbit_distances hz hw g hgw)
    have hg : g ∈ MulAction.stabilizer triangleGroup center :=
      MulAction.mem_stabilizer_iff.mpr (inv_smul_eq_iff.mp hfix).symm
    rw [center_stabilizer] at hg
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨n, by rw [hn]; exact hgw⟩
  · rintro ⟨n, hn⟩
    exact (ambientProjection_eq_iff triangleGroup z w).mpr ⟨r ^ n, hn⟩

theorem outerSide_halfTurn {z : ℍ} (hz : z ∈ doubledSector) (hside : modulusSq z = u ^ 2) :
    (h : ℍ ≃ᵢ ℍ) z ∈ doubledSector ∧ pTriangle ((h : ℍ ≃ᵢ ℍ) z) = pTriangle z := by
  obtain ⟨hre, him⟩ := halfTurn_side_coordinates z hside
  have hm : modulusSq ((h : ℍ ≃ᵢ ℍ) z) = modulusSq z := by
    rw [modulusSq_eq, modulusSq_eq, hre, him, neg_sq]
  constructor
  · change |2 * ((h : ℍ ≃ᵢ ℍ) z).re| ≤
      (Real.sqrt 2 - 1) * (modulusSq ((h : ℍ ≃ᵢ ℍ) z) - 1) ∧
        modulusSq ((h : ℍ ≃ᵢ ℍ) z) ≤ u ^ 2
    rwa [hre, hm, mul_neg, abs_neg]
  · exact ((ambientProjection_eq_iff triangleGroup z ((h : ℍ ≃ᵢ ℍ) z)).mpr ⟨h, rfl⟩).symm

end Bolza.R2EOctagonBelyiSide.SectorOrbit
