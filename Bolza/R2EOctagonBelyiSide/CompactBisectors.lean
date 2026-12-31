/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
public import Bolza.ThinPartNativeHalfspaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual side translations bound the nearest-orbit cell in Klein coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CompactBisectors

open scoped UpperHalfPlane MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.R2AOctagonGenerators (lambdaB_eq_closure)
open Bolza.R2AOctagonGenerators.MatrixBase (R D theta u uInv u_mul_uInv coe_D coe_rotation
  rotation_pow uInv_eq_inv)
open Bolza.R2EOctagonBelyiSide.Action (octagonGroup)
open Bolza.R2EOctagonBelyiSide.Points (center vertical one_lt_u r_pow_center)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open ThinPartNativeDirichlet (cell)
open ThinPartNativeHalfspaces (distance_le_iff_cut cut coordinates)

local notation "rIso" => Bolza.R2EOctagonBelyiSide.Action.rotation
local notation "dIso" => nativeSL2 D

/-- Squared Euclidean modulus in upper half-plane coordinates. -/
def modulusSq (z : ℍ) : ℝ := Complex.normSq (z : ℂ)

theorem modulusSq_eq (z : ℍ) : modulusSq z = z.re ^ 2 + z.im ^ 2 := by
  simp only [modulusSq, Complex.normSq_apply, pow_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]

theorem vertical_re (t : ℝ) (ht : 0 < t) : (vertical t ht).re = 0 := by
  change ((t : ℂ) * Complex.I).re = 0
  simp [Complex.mul_re]

theorem vertical_im (t : ℝ) (ht : 0 < t) : (vertical t ht).im = t := by
  change ((t : ℂ) * Complex.I).im = t
  simp [Complex.mul_im]

theorem u_pos : 0 < u := zero_lt_one.trans one_lt_u

private theorem uInv_pos : 0 < uInv := uInv_eq_inv ▸ inv_pos.mpr u_pos

private theorem uInv_lt_one : uInv < 1 := by
  rw [uInv_eq_inv]
  exact (inv_lt_one₀ u_pos).mpr one_lt_u

private theorem diagonal_center {g : SL(2, ℝ)} {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hvprod : v * w = 1)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![v, 0; 0, w]) :
    nativeSL2 g center = vertical (v ^ 2) (sq_pos_of_pos hv) := by
  apply UpperHalfPlane.coe_injective
  rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hcast : ((v : ℂ) * (w : ℂ)) = 1 := by exact_mod_cast hvprod
  simp [Algebra.algebraMap_self_apply, hg, vertical, div_eq_iff hw']
  linear_combination (-(v : ℂ) * Complex.I) * hcast

theorem d_center : dIso center = vertical (u ^ 2) (sq_pos_of_pos u_pos) :=
  diagonal_center u_pos uInv_pos u_mul_uInv coe_D

private theorem d_inv_center :
    dIso⁻¹ center = vertical (uInv ^ 2) (sq_pos_of_pos uInv_pos) := by
  rw [← map_inv]
  apply diagonal_center uInv_pos u_pos ((mul_comm uInv u).trans u_mul_uInv)
  rw [coe_inv, coe_D, Matrix.adjugate_fin_two_of]
  simp

private theorem side_mem (j : Fin 4) :
    (rIso ^ j.val)⁻¹ * dIso * rIso ^ j.val ∈ octagonGroup := by
  change _ ∈ Bolza.BolzaQuaternionOrder.lambdaB.map nativeSL2
  rw [lambdaB_eq_closure]
  refine ⟨_, Subgroup.subset_closure ⟨j, rfl⟩, ?_⟩
  simp only [map_mul, map_inv, map_pow, Bolza.R2EOctagonBelyiSide.Action.rotation]

private theorem side_inv_mem (j : Fin 4) :
    (rIso ^ j.val)⁻¹ * dIso⁻¹ * rIso ^ j.val ∈ octagonGroup := by
  have he := octagonGroup.inv_mem (side_mem j)
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using he

private theorem rotated_distance_le (z : ℍ) (hz : z ∈ cell octagonGroup center)
    (j : Fin 4) (g : ℍ ≃ᵢ ℍ)
    (hg : (rIso ^ j.val)⁻¹ * g * rIso ^ j.val ∈ octagonGroup) :
    dist ((rIso ^ j.val) z) center ≤ dist ((rIso ^ j.val) z) (g center) := by
  let k := rIso ^ j.val
  have hc : k center = center := r_pow_center j.val
  have h := hz ⟨k⁻¹ * g * k, hg⟩
  have he : k ((k⁻¹ * g * k) center) = g center := by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hc, IsometryEquiv.apply_inv_self]
  have hleft : dist (k z) center = dist z center := by
    simpa only [hc] using k.dist_eq z center
  have hright : dist (k z) (g center) = dist z ((k⁻¹ * g * k) center) := by
    simpa only [he] using k.dist_eq z ((k⁻¹ * g * k) center)
  calc
    dist (k z) center = dist z center := hleft
    _ ≤ dist z ((k⁻¹ * g * k) center) := h
    _ = dist (k z) (g center) := hright.symm

private theorem vertical_cut (z : ℍ) {t : ℝ} (ht : 0 < t)
    (h : dist z center ≤ dist z (vertical t ht)) :
    (t - 1) * (modulusSq z - t) ≤ 0 := by
  have hc := (distance_le_iff_cut z center (vertical t ht)).mp h
  rw [modulusSq_eq]
  simp only [cut, coordinates, center, UpperHalfPlane.I_re, UpperHalfPlane.I_im,
    vertical_re, vertical_im] at hc
  nlinarith only [hc]

/-- The radial constraints from the opposite two sides, after rotating their axis to the vertical. -/
theorem radial_bounds (z : ℍ) (hz : z ∈ cell octagonGroup center) (j : Fin 4) :
    uInv ^ 2 ≤ modulusSq ((rIso ^ j.val) z) ∧ modulusSq ((rIso ^ j.val) z) ≤ u ^ 2 := by
  have hdown := rotated_distance_le z hz j dIso⁻¹ (side_inv_mem j)
  have hup := rotated_distance_le z hz j dIso (side_mem j)
  rw [d_inv_center] at hdown
  rw [d_center] at hup
  have hlo := vertical_cut _ _ hdown
  have hhi := vertical_cut _ _ hup
  have hd : uInv ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ uInv_pos.le zero_le_one).mpr uInv_lt_one
  have hu : 1 < u ^ 2 := by
    simpa only [one_pow] using (sq_lt_sq₀ zero_le_one u_pos.le).mpr one_lt_u
  have hlo' : 0 ≤ modulusSq ((rIso ^ j.val) z) - uInv ^ 2 := by
    by_contra! hn
    exact (not_lt_of_ge hlo) (mul_pos_of_neg_of_neg (sub_neg.mpr hd) hn)
  exact ⟨sub_nonneg.mp hlo', sub_nonpos.mp (nonpos_of_mul_nonpos_right hhi (sub_pos.mpr hu))⟩

def direction (θ' : ℝ) (z : ℍ) : ℝ :=
  Real.cos (2 * θ') * (modulusSq z - 1) + Real.sin (2 * θ') * (2 * z.re)

private theorem normSq_linear (z : ℍ) (k l : ℝ) :
    Complex.normSq ((k : ℂ) * (z : ℂ) + (l : ℂ)) =
      k ^ 2 * modulusSq z + 2 * k * l * z.re + l ^ 2 := by
  rw [modulusSq_eq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    zero_add, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

private theorem k_coefficients (t : ℝ) (z : ℍ) :
    let N := Complex.normSq ((Real.cos t : ℂ) * (z : ℂ) + (Real.sin t : ℂ))
    let M := Complex.normSq ((↑(-Real.sin t) : ℂ) * (z : ℂ) + (Real.cos t : ℂ))
    0 < M ∧ N + M = modulusSq z + 1 ∧ N - M = direction t z ∧
      modulusSq (nativeSL2 (Bolza.R2AOctagonGenerators.MatrixBase.rotation t) z) = N / M := by
  dsimp only
  let g := Bolza.R2AOctagonGenerators.MatrixBase.rotation t
  have hd : (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
  have hd' : (↑(-Real.sin t) : ℂ) * (z : ℂ) + (Real.cos t : ℂ) ≠ 0 := by
    simpa [g, coe_rotation] using hd
  refine ⟨Complex.normSq_pos.mpr hd', ?_, ?_, ?_⟩
  · simp only [normSq_linear, neg_sq]
    linear_combination (modulusSq z + 1) * Real.sin_sq_add_cos_sq t
  · simp only [direction, normSq_linear, neg_sq, Real.cos_two_mul', Real.sin_two_mul]
    ring
  · unfold modulusSq
    rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.normSq_div]
    simp [Algebra.algebraMap_self_apply, coe_rotation]

/-- The vertical Klein coordinate centered at the octagon center. -/
def axisRatio (z : ℍ) : ℝ := (modulusSq z - 1) / (modulusSq z + 1)

theorem axisRatio_rotation (t : ℝ) (z : ℍ) :
    axisRatio (nativeSL2 (Bolza.R2AOctagonGenerators.MatrixBase.rotation t) z) =
      direction t z / (modulusSq z + 1) := by
  let N := Complex.normSq ((Real.cos t : ℂ) * (z : ℂ) + (Real.sin t : ℂ))
  let M := Complex.normSq ((↑(-Real.sin t) : ℂ) * (z : ℂ) + (Real.cos t : ℂ))
  have H : 0 < M ∧ N + M = modulusSq z + 1 ∧ N - M = direction t z ∧
      modulusSq (nativeSL2 (Bolza.R2AOctagonGenerators.MatrixBase.rotation t) z) = N / M :=
    k_coefficients t z
  obtain ⟨hM, hsum, hdir, hratio⟩ := H
  have hsub : N / M - 1 = (N - M) / M := by rw [sub_div, div_self hM.ne']
  have hadd : N / M + 1 = (N + M) / M := by rw [add_div, div_self hM.ne']
  rw [axisRatio, hratio, ← hdir, ← hsum]
  calc
    (N / M - 1) / (N / M + 1) = ((N - M) / M) / ((N + M) / M) := by rw [hsub, hadd]
    _ = (N - M) / (N + M) := div_div_div_cancel_right₀ hM.ne' _ _

/-- The four axes give the eight signed supporting inequalities with the side height retained. -/
theorem directional_bounds (z : ℍ) (hz : z ∈ cell octagonGroup center) (j : Fin 4)
    (hheight : u ^ 2 ≤ 23) :
    |direction ((j.val : ℝ) * theta) z| ≤ 11 / 12 * (modulusSq z + 1) := by
  let t := (j.val : ℝ) * theta
  obtain ⟨hM, hsum, hdir, hrat⟩ := k_coefficients t z
  have hr : rIso ^ j.val =
      nativeSL2 (Bolza.R2AOctagonGenerators.MatrixBase.rotation t) := by
    rw [Bolza.R2EOctagonBelyiSide.Action.rotation, ← map_pow, R, rotation_pow]
  have hb := radial_bounds z hz j
  rw [hr, hrat] at hb
  have hup := (div_le_iff₀ hM).mp (hb.2.trans hheight)
  have hone : 1 ≤ 23 * uInv ^ 2 := by
    have he : u ^ 2 * uInv ^ 2 = 1 := by rw [← mul_pow, u_mul_uInv, one_pow]
    rw [← he]
    exact mul_le_mul_of_nonneg_right hheight (sq_nonneg _)
  have hlow := (le_div_iff₀ hM).mp hb.1
  have hlow' := mul_le_mul_of_nonneg_left hone hM.le
  have hlow'' := mul_le_mul_of_nonneg_left hlow (by norm_num : 0 ≤ (23 : ℝ))
  change |direction t z| ≤ _
  rw [← hdir, ← hsum, abs_le]
  constructor <;> nlinarith only [hlow', hlow'', hup]

end Bolza.R2EOctagonBelyiSide.CompactBisectors
