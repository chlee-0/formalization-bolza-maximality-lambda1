/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.AngularSector
public import Bolza.R2EOctagonBelyiSide.ConeExhaustion
import Mathlib.Tactic.NormNum

/-! Exactly the radial identifications made by the center stabilizer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.RadialPairing

open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.AngularSector
open Bolza.R2EOctagonBelyiSide.Character (q q_r_order)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (axisRatio modulusSq)
open Bolza.R2EOctagonBelyiSide.ConeExhaustion (point_eq_center)
open Bolza.R2EOctagonBelyiSide.Points (center r_pow_center)
open Bolza.R2EOctagonBelyiSide.SectorDistance (modulusSq_ge_one)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

local notation "Y(" z ")" => modulusSq z - 1
local notation "X(" z ")" => 2 * UpperHalfPlane.re z
local notation "T(" z ")" => modulusSq z + 1
local notation "b" => Real.sqrt 2 - 1

def paired (z w : ℍ) : Prop :=
  z = w ∨ (X(z) = b * Y(z) ∧ (r : ℍ ≃ᵢ ℍ) z = w) ∨
    (X(z) = -(b * Y(z)) ∧ (↑(r⁻¹) : ℍ ≃ᵢ ℍ) z = w)

private theorem r_order : orderOf r = 8 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one r_pow_eight)
  simpa only [q_r_order] using orderOf_map_dvd q r

private theorem reduce_power (n : ℤ) : ∃ j : ℕ, j < 8 ∧ r ^ j = r ^ n := by
  have hnon : 0 ≤ n % (8 : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hlt : n % (8 : ℤ) < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have he : r ^ (n % (8 : ℤ)) = r ^ n := by
    simpa only [r_order, Nat.cast_ofNat] using zpow_mod_orderOf r n
  refine ⟨(n % 8).toNat, by omega, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnon]
  exact he

private theorem Y_pos {z : ℍ} (hz : z ∈ doubledSector) (hne : z ≠ center) : 0 < Y(z) := by
  apply sub_pos.mpr
  exact lt_of_le_of_ne (modulusSq_ge_one hz) (fun he => hne (point_eq_center hz he.symm))

private theorem T_pos (z : ℍ) : 0 < T(z) :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one

theorem axisRatio_max_on_sector {z : ℍ} (hz : z ∈ doubledSector) {j : ℕ} (hj : j < 8) :
    axisRatio ((↑(r ^ j) : ℍ ≃ᵢ ℍ) z) ≤ axisRatio z := by
  by_cases h : z = center
  · rw [h, r_pow_center]
  · rw [axisRatio_power, axisRatio, div_le_div_iff_of_pos_right (T_pos z)]
    exact (angular_max_and_eq hj (Y_pos hz h) hz.1).1

private theorem paired_of_power {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (n : ℤ) (hzw : (↑(r ^ n) : ℍ ≃ᵢ ℍ) z = w) : paired z w := by
  obtain ⟨j, hj, hjn⟩ := reduce_power n
  have hjw : (↑(r ^ j) : ℍ ≃ᵢ ℍ) z = w := by rw [hjn]; exact hzw
  by_cases hc : z = center
  · subst z
    exact Or.inl ((r_pow_center j).symm.trans hjw)
  obtain ⟨k, hk, hkn⟩ := reduce_power (-n)
  have hkz : (↑(r ^ k) : ℍ ≃ᵢ ℍ) w = z := by
    rw [hkn, zpow_neg]
    change (↑(r ^ n) : ℍ ≃ᵢ ℍ)⁻¹ w = z
    rw [← hzw, IsometryEquiv.inv_apply_self]
  have hjle := axisRatio_max_on_sector hz hj
  have hkle := axisRatio_max_on_sector hw hk
  rw [hjw] at hjle
  rw [hkz] at hkle
  have ha : axisRatio w = axisRatio z := le_antisymm hjle hkle
  have hbin : angular j X(z) Y(z) / T(z) = Y(z) / T(z) := by
    rw [← axisRatio_power, hjw]
    exact ha
  have he : angular j X(z) Y(z) = Y(z) := by
    have hE := congrArg (fun t : ℝ => t * T(z)) hbin
    change angular j X(z) Y(z) / T(z) * T(z) = Y(z) / T(z) * T(z) at hE
    simpa only [div_mul_cancel₀ _ (T_pos z).ne'] using hE
  rcases (angular_max_and_eq hj (Y_pos hz hc) hz.1).2 he with h0 | ⟨h1, hx⟩ | ⟨h7, hx⟩
  · left
    simpa only [h0, pow_zero, OneMemClass.coe_one, IsometryEquiv.coe_one, id_eq] using hjw
  · right; left
    exact ⟨hx, by simpa only [h1, pow_one] using hjw⟩
  · have hr7 : r ^ (7 : ℕ) = r⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ]
      exact r_pow_eight
    exact Or.inr (Or.inr ⟨hx, by simpa only [h7, hr7] using hjw⟩)

theorem paired_iff_power {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector) :
    paired z w ↔ ∃ n : ℤ, (↑(r ^ n) : ℍ ≃ᵢ ℍ) z = w := by
  constructor
  · rintro (rfl | ⟨_, h⟩ | ⟨_, h⟩)
    · exact ⟨0, by rw [zpow_zero, OneMemClass.coe_one, IsometryEquiv.coe_one] <;> rfl⟩
    · exact ⟨1, by simpa only [zpow_one] using h⟩
    · exact ⟨-1, by simpa only [zpow_neg_one] using h⟩
  · rintro ⟨n, hn⟩
    exact paired_of_power hz hw n hn

theorem paired_projects {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (h : paired z w) : pTriangle z = pTriangle w := by
  obtain ⟨n, hn⟩ := (paired_iff_power hz hw).mp h
  exact (ambientProjection_eq_iff triangleGroup z w).mpr ⟨r ^ n, hn⟩

theorem paired_symm {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (h : paired z w) : paired w z := by
  obtain ⟨n, hn⟩ := (paired_iff_power hz hw).mp h
  apply (paired_iff_power hw hz).mpr
  refine ⟨-n, ?_⟩
  rw [zpow_neg]
  change (↑(r ^ n) : ℍ ≃ᵢ ℍ)⁻¹ w = z
  rw [← hn, IsometryEquiv.inv_apply_self]

end Bolza.R2EOctagonBelyiSide.RadialPairing
