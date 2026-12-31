/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.ConeInvolution
public import Bolza.R2EOctagonBelyiSide.SideHalfTurn
public import Bolza.R2EOctagonBelyiSide.TriangleSector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The literal reflection about the center–midpoint ray and its boundary motions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorReflection

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.BranchIsolation (fixed_point_unique)
open Bolza.R2EOctagonBelyiSide.Character (q)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq axisRatio)
open Bolza.R2EOctagonBelyiSide.ConeInvolution (q_r_pow_ne_one)
open Bolza.R2EOctagonBelyiSide.Points (center rotation_center)
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_side_coordinates)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector axisRatio_r axisRatio_r_inv)

local notation "X(" z ")" => 2 * UpperHalfPlane.re z
local notation "Y(" z ")" => modulusSq z - 1
local notation "b" => Real.sqrt 2 - 1

def mirror (z : ℍ) : ℍ := ⟨⟨-z.re, z.im⟩, z.im_pos⟩

@[simp] theorem mirror_re (z : ℍ) : (mirror z).re = -z.re := rfl
@[simp] theorem mirror_im (z : ℍ) : (mirror z).im = z.im := rfl

@[simp] theorem mirror_mirror (z : ℍ) : mirror (mirror z) = z :=
  UpperHalfPlane.ext_re_im (by simp) rfl

theorem mirror_center : mirror center = center :=
  UpperHalfPlane.ext_re_im (by simp only [mirror_re, UpperHalfPlane.I_re, neg_zero]) rfl

@[simp] theorem mirror_modulusSq (z : ℍ) : modulusSq (mirror z) = modulusSq z := by
  rw [modulusSq_eq (mirror z), modulusSq_eq z, mirror_re, mirror_im, neg_sq]

theorem mirror_mem_sector {z : ℍ} (hz : z ∈ doubledSector) : mirror z ∈ doubledSector := by
  change |X(z)| ≤ b * Y(z) ∧ modulusSq z ≤ u ^ 2 at hz
  change |X(mirror z)| ≤ b * Y(mirror z) ∧ modulusSq (mirror z) ≤ u ^ 2
  simpa only [mirror_re, mirror_modulusSq, mul_neg, abs_neg] using hz

theorem halfTurn_eq_mirror {z : ℍ} (hz : modulusSq z = u ^ 2) :
    (h : ℍ ≃ᵢ ℍ) z = mirror z := by
  obtain ⟨hre, him⟩ := halfTurn_side_coordinates z hz
  exact UpperHalfPlane.ext_re_im hre him

private theorem modulusSq_eq_of_axisRatio {z w : ℍ} (he : axisRatio z = axisRatio w) :
    modulusSq z = modulusSq w := by
  have hp (v : ℍ) : 0 < modulusSq v + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  change (modulusSq z - 1) / (modulusSq z + 1) = (modulusSq w - 1) / (modulusSq w + 1) at he
  have hcross := (div_eq_div_iff (hp z).ne' (hp w).ne').mp he
  linear_combination hcross / 2

private theorem cosh_dist_center (z : ℍ) :
    Real.cosh (dist z center) = (modulusSq z + 1) / (2 * z.im) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one, modulusSq_eq]

private theorem motion_preserving_axis_mirror (g : triangleGroup) (h1 : g ≠ 1)
    (hfix : (g : ℍ ≃ᵢ ℍ) center = center) (z : ℍ)
    (hax : axisRatio ((g : ℍ ≃ᵢ ℍ) z) = axisRatio z) :
    (g : ℍ ≃ᵢ ℍ) z = mirror z := by
  let w := (g : ℍ ≃ᵢ ℍ) z
  have hm : modulusSq w = modulusSq z := modulusSq_eq_of_axisRatio hax
  have hd : dist w center = dist z center := by
    simpa only [hfix] using (g : ℍ ≃ᵢ ℍ).dist_eq z center
  have hc := congrArg Real.cosh hd
  rw [cosh_dist_center w, cosh_dist_center z, hm] at hc
  have hden (v : ℍ) : 2 * v.im ≠ 0 := mul_ne_zero (by norm_num) v.im_ne_zero
  have he := (div_eq_div_iff (hden w) (hden z)).mp hc
  have hnum : modulusSq z + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one).ne'
  have him : w.im = z.im := by
    have hh := mul_left_cancel₀ hnum he
    linarith only [hh]
  have hsq : w.re ^ 2 = z.re ^ 2 := by
    rw [modulusSq_eq w, modulusSq_eq z, him] at hm
    linarith only [hm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hh | hh
  · have hw : w = z := UpperHalfPlane.ext_re_im hh him
    have hz : z = center := fixed_point_unique g h1 hfix hw
    rw [hz, hfix, mirror_center]
  · exact UpperHalfPlane.ext_re_im hh him

private theorem r_ne_one : r ≠ 1 := by
  intro h1
  apply q_r_pow_ne_one (n := 1) (by norm_num) (by norm_num)
  rw [pow_one, h1, map_one]

private theorem axial_coefficient (y : ℝ) :
    Real.sqrt 2 / 2 * y + Real.sqrt 2 / 2 * (b * y) = y := by
  linear_combination (y / 2) * Bolza.BolzaQuaternionOrder.sqrt2_mul

theorem positiveRay_eq_mirror {z : ℍ} (hx : X(z) = b * Y(z)) :
    (r : ℍ ≃ᵢ ℍ) z = mirror z := by
  apply motion_preserving_axis_mirror r r_ne_one rotation_center
  rw [axisRatio_r, hx, axial_coefficient] <;> rfl

theorem negativeRay_eq_mirror {z : ℍ} (hx : X(z) = -(b * Y(z))) :
    (↑(r⁻¹) : ℍ ≃ᵢ ℍ) z = mirror z := by
  have hr0 : r • center = center := rotation_center
  have hr : (r⁻¹ : triangleGroup) • center = center := inv_smul_eq_iff.mpr hr0.symm
  have hne : (r⁻¹ : triangleGroup) ≠ 1 := fun he => r_ne_one (inv_eq_one.mp he)
  apply motion_preserving_axis_mirror r⁻¹ hne hr
  rw [axisRatio_r_inv, hx, mul_neg, sub_neg_eq_add, axial_coefficient] <;> rfl

end Bolza.R2EOctagonBelyiSide.SectorReflection
