/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CenterCell
public import Bolza.R2EOctagonBelyiSide.CompactBisectors
public import Bolza.R2EOctagonBelyiSide.OctagonTopology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reduction of triangle orbits to the bounded sector between consecutive vertex rays. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TriangleSector

open Topology Set
open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R theta u rotation_inv)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CenterCell
open Bolza.R2EOctagonBelyiSide.CompactBisectors
open Bolza.R2EOctagonBelyiSide.Points (rotation_center)
open Bolza.R2EOctagonBelyiSide.OctagonTopology (localDisjoint)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)
open ThinPartNativeDirichlet (cell translates_cover)
open ThinPartUniformizingAction (nativeSL2)

local notation "O" => Points.center
local notation "Y(" z ")" => modulusSq z - 1
local notation "X(" z ")" => 2 * UpperHalfPlane.re z
local notation "T(" z ")" => modulusSq z + 1
local notation "s" => Real.sqrt 2 / 2

theorem axisRatio_r (z : ℍ) :
    axisRatio ((r : ℍ ≃ᵢ ℍ) z) = (s * Y(z) + s * X(z)) / T(z) := by
  change axisRatio (nativeSL2 R z) = _
  rw [R, axisRatio_rotation, direction, theta,
    show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem axisRatio_r_inv (z : ℍ) :
    axisRatio ((↑(r⁻¹) : ℍ ≃ᵢ ℍ) z) = (s * Y(z) - s * X(z)) / T(z) := by
  change axisRatio ((nativeSL2 R)⁻¹ z) = _
  rw [← map_inv, R, rotation_inv, axisRatio_rotation, direction, theta,
    show 2 * -(Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, neg_mul]
  simp only [sub_eq_add_neg]

private theorem sector_of_axial_maximum (v : ℍ)
    (hplus : axisRatio ((r : ℍ ≃ᵢ ℍ) v) ≤ axisRatio v)
    (hminus : axisRatio ((↑(r⁻¹) : ℍ ≃ᵢ ℍ) v) ≤ axisRatio v) :
    |X(v)| ≤ (Real.sqrt 2 - 1) * Y(v) := by
  have hT : 0 < T(v) := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  rw [axisRatio_r, axisRatio, div_le_div_iff_of_pos_right hT] at hplus
  rw [axisRatio_r_inv, axisRatio, div_le_div_iff_of_pos_right hT] at hminus
  have hmul : Real.sqrt 2 * s = 1 := by
    linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul / 2
  have hp := mul_le_mul_of_nonneg_left hplus (Real.sqrt_nonneg 2)
  have hm := mul_le_mul_of_nonneg_left hminus (Real.sqrt_nonneg 2)
  simp only [mul_add, ← mul_assoc, hmul, one_mul] at hp
  simp only [mul_sub, ← mul_assoc, hmul, one_mul] at hm
  rw [abs_le, sub_mul, one_mul]
  exact ⟨by linarith only [hm], by linarith only [hp]⟩

theorem rotate_into_sector (w : ℍ) :
    ∃ k : triangleGroup, (k : ℍ ≃ᵢ ℍ) O = O ∧
      |X((k : ℍ ≃ᵢ ℍ) w)| ≤ (Real.sqrt 2 - 1) * Y((k : ℍ ≃ᵢ ℍ) w) := by
  classical
  let S := MulAction.stabilizer triangleGroup O
  letI finiteCenter : Finite S :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := triangleGroup) O).to_subtype
  letI fintypeCenter : Fintype S := Fintype.ofFinite S
  let f : S → ℝ := fun k => axisRatio (((k : triangleGroup) : ℍ ≃ᵢ ℍ) w)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ f ⟨1, Finset.mem_univ _⟩
  let rr : S := ⟨r, MulAction.mem_stabilizer_iff.mpr rotation_center⟩
  let v := ((k : triangleGroup) : ℍ ≃ᵢ ℍ) w
  have hplus : axisRatio ((r : ℍ ≃ᵢ ℍ) v) ≤ axisRatio v := hk (rr * k) (Finset.mem_univ _)
  have hminus : axisRatio ((↑(r⁻¹) : ℍ ≃ᵢ ℍ) v) ≤ axisRatio v :=
    hk (rr⁻¹ * k) (Finset.mem_univ _)
  exact ⟨k, MulAction.mem_stabilizer_iff.mp k.property, sector_of_axial_maximum v hplus hminus⟩

/-- The wedge about the center–midpoint ray cut by the side radius. -/
def doubledSector : Set ℍ :=
  {z | |X(z)| ≤ (Real.sqrt 2 - 1) * Y(z) ∧ modulusSq z ≤ u ^ 2}

theorem doubledSector_surjects : SurjOn pTriangle doubledSector univ := by
  intro y _
  obtain ⟨z, rfl⟩ := pTriangle_isOpenQuotientMap.surjective y
  obtain ⟨g, w, hw, hg⟩ := translates_cover octagonGroup localDisjoint O z
  obtain ⟨k, hk, hsector⟩ := rotate_into_sector w
  let v := (k : ℍ ≃ᵢ ℍ) w
  have hv : v ∈ cell octagonGroup O := center_cell_preserved k hk hw
  have hcap : modulusSq v ≤ u ^ 2 := by
    simpa only [Fin.val_zero, pow_zero, IsometryEquiv.coe_one, id_eq]
      using (radial_bounds v hv (0 : Fin 4)).2
  have hkv : pTriangle w = pTriangle v :=
    (ambientProjection_eq_iff triangleGroup w v).mpr ⟨k, rfl⟩
  have hwz : pTriangle w = pTriangle z := (ambientProjection_eq_iff triangleGroup w z).mpr
    ⟨⟨(g : ℍ ≃ᵢ ℍ), octagon_le_triangle g.property⟩, hg⟩
  exact ⟨v, ⟨hsector, hcap⟩, hkv.symm.trans hwz⟩

end Bolza.R2EOctagonBelyiSide.TriangleSector
