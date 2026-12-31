/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SphereAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.CircleCrossRatio

open Complex Metric Topology
open scoped ComplexConjugate
open R2EOctagonBelyiSide.SphereAffine
open R2EOctagonBelyiSide.SphereReciprocal (reciprocal reciprocal_coe reciprocal_zero)

private theorem conj_eq_inv_of_circle {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    conj z = z⁻¹ := by
  have hn := mem_sphere_zero_iff_norm.mp hz
  have hm : z * conj z = 1 := by rw [Complex.mul_conj', hn]; norm_num
  exact eq_inv_of_mul_eq_one_right hm

/-- In the reciprocal coordinate based at the third mark, conjugation has
the same affine formula at every other point of the circle. -/
private theorem conj_reciprocal_difference {z c : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (hc : c ∈ sphere (0 : ℂ) 1) (hne : z ≠ c) :
    conj (1 / (z - c)) = -c - c ^ 2 * (1 / (z - c)) := by
  have nonzero {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : w ≠ 0 := by
    have hn := mem_sphere_zero_iff_norm.mp hw
    intro he
    simp [he] at hn
  have hz0 := nonzero hz
  have hc0 := nonzero hc
  rw [map_div₀, map_one, map_sub, conj_eq_inv_of_circle hz, conj_eq_inv_of_circle hc]
  have hsub : z⁻¹ - c⁻¹ = -(z - c) / (z * c) := by
    field_simp [hz0, hc0] <;> ring
  rw [hsub]
  field_simp [sub_ne_zero.mpr hne, hz0, hc0] <;> ring

private theorem ratio_im_zero {a b c z : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hc : c ∈ sphere (0 : ℂ) 1) (hz : z ∈ sphere (0 : ℂ) 1)
    (hac : a ≠ c) (hbc : b ≠ c) (hzc : z ≠ c) :
    ((1 / (z - c) - 1 / (a - c)) / (1 / (b - c) - 1 / (a - c))).im = 0 := by
  have hn := mem_sphere_zero_iff_norm.mp hc
  have hc0 : c ≠ 0 := by intro he; simp [he] at hn
  apply Complex.conj_eq_iff_im.mp
  rw [map_div₀, map_sub, map_sub, conj_reciprocal_difference hz hc hzc,
    conj_reciprocal_difference ha hc hac, conj_reciprocal_difference hb hc hbc]
  simp only [show ∀ x y : ℂ, -c - c ^ 2 * x - (-c - c ^ 2 * y) = -(c ^ 2) * (x - y)
    from fun x y => by ring]
  exact mul_div_mul_left _ _ (neg_ne_zero.mpr (pow_ne_zero 2 hc0))

/-- This conformal normalization sends the three circle marks to 0, 1
and infinity. Its finite circle values are real. -/
theorem exists_normalization {a b c : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1)
    (hc : c ∈ sphere (0 : ℂ) 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ M : SphereAut,
      M (a : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
      M (b : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
      M (c : OnePoint ℂ) = OnePoint.infty ∧
      ∀ z ∈ sphere (0 : ℂ) 1, z ≠ c →
        ∃ w : ℂ, w.im = 0 ∧ M (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  let d : SphereAut := (affineAut 1 (-c) one_ne_zero).trans reciprocalAut
  have hd (z : ℂ) (hz : z ≠ c) : d (z : OnePoint ℂ) = ((1 / (z - c) : ℂ) : OnePoint ℂ) := by
    change reciprocal (affine 1 (-c) one_ne_zero (z : OnePoint ℂ)) = _
    rw [affine_coe, one_mul, ← sub_eq_add_neg, reciprocal_coe (sub_ne_zero.mpr hz)]
  let x : ℂ := 1 / (a - c)
  let y : ℂ := 1 / (b - c)
  have hyx : y - x ≠ 0 := by
    intro h
    apply hab
    exact OnePoint.coe_injective (d.injective ((hd a hac).trans
      ((congrArg ((↑) : ℂ → OnePoint ℂ) (sub_eq_zero.mp h).symm).trans (hd b hbc).symm)))
  let M : SphereAut := d.trans (affineAut (y - x)⁻¹ (-((y - x)⁻¹ * x)) (inv_ne_zero hyx))
  have hM (z : ℂ) (hz : z ≠ c) :
      M (z : OnePoint ℂ) = (((1 / (z - c) - x) / (y - x) : ℂ) : OnePoint ℂ) := by
    change affine (y - x)⁻¹ (-((y - x)⁻¹ * x)) (inv_ne_zero hyx) (d (z : OnePoint ℂ)) = _
    rw [hd z hz, affine_coe, OnePoint.coe_eq_coe, ← sub_eq_add_neg, ← mul_sub]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨M, ?_, ?_, ?_, fun z hz hzc => ⟨_, ratio_im_zero ha hb hc hz hac hbc hzc, hM z hzc⟩⟩
  · rw [hM a hac]
    change (((x - x) / (y - x) : ℂ) : OnePoint ℂ) = _
    rw [sub_self, zero_div]
  · rw [hM b hbc]
    change (((y - x) / (y - x) : ℂ) : OnePoint ℂ) = _
    rw [div_self hyx]
  · have he : d (c : OnePoint ℂ) = OnePoint.infty := by
      change reciprocal (affine 1 (-c) one_ne_zero (c : OnePoint ℂ)) = _
      rw [affine_coe, one_mul, add_neg_cancel, reciprocal_zero]
    change affine (y - x)⁻¹ (-((y - x)⁻¹ * x)) (inv_ne_zero hyx) (d (c : OnePoint ℂ)) = _
    rw [he, affine_infty]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.CircleCrossRatio
