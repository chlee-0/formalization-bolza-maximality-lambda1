/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeSides
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Near each open edge, one of the two neighboring interiors represents every off-edge point. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.PairedEdges

open Filter Topology
open scoped ComplexConjugate UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.Action (r h)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (axisRatio modulusSq u_pos)
open Bolza.R2EOctagonBelyiSide.SectorReflection
open Bolza.R2EOctagonBelyiSide.SideHalfTurn (halfTurn_formula)
open Bolza.R2EOctagonBelyiSide.TriangleSector (axisRatio_r axisRatio_r_inv)
open Bolza.R2TriangleMap.EdgeSides
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)

theorem mirror_continuous : Continuous mirror := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun z : ℍ => (mirror z : ℂ))
  have he : (fun z : ℍ => (mirror z : ℂ)) = fun z : ℍ => conj (-(z : ℂ)) := by
    funext z
    apply Complex.ext <;> simp
  rw [he]
  exact Complex.conjLIE.continuous.comp UpperHalfPlane.continuous_coe.neg

private theorem mirror_of_re_zero {z : ℍ} (hz : z.re = 0) : mirror z = z :=
  UpperHalfPlane.ext_re_im (by rw [mirror_re, hz, neg_zero]) rfl

theorem eventually_axis {z : ℍ} (hx : z.re = 0) (hr : 0 < radial z) (ho : 0 < outer z) :
    ∀ᶠ w : ℍ in 𝓝 z, w.re ≠ 0 →
      (w : ℂ) ∈ openTriangle ∨ (mirror w : ℂ) ∈ openTriangle := by
  have hr' : 0 < radial (mirror z) := by rwa [mirror_of_re_zero hx]
  filter_upwards [continuousAt_const.eventually_lt continuous_radial.continuousAt hr,
    continuousAt_const.eventually_lt (continuous_radial.comp mirror_continuous).continuousAt hr',
    continuousAt_const.eventually_lt continuous_outer.continuousAt ho] with w hw hw' hwo
  intro hne
  rcases hne.lt_or_gt with hn | hp
  · exact Or.inr (openTriangle_of_pos (by simpa only [mirror_re] using neg_pos.mpr hn)
      hw' (by simpa only [outer, mirror_modulusSq] using hwo))
  · exact Or.inl (openTriangle_of_pos hp hw hwo)

local notation "s" => Real.sqrt 2 / 2

private theorem rotation_factor : s * (Real.sqrt 2 - 1) = 1 - s := by
  linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul / 2

private theorem radial_difference (z : ℍ) :
    axisRatio z - axisRatio ((r : ℍ ≃ᵢ ℍ) z) = s * radial z / (modulusSq z + 1) := by
  rw [axisRatio_r, axisRatio, ← sub_div]
  congr 1
  rw [radial]
  linear_combination -(modulusSq z - 1) * rotation_factor

private theorem radial_mirror_difference (w : ℍ) :
    axisRatio w - axisRatio ((↑(r⁻¹) : ℍ ≃ᵢ ℍ) w) =
      s * radial (mirror w) / (modulusSq w + 1) := by
  rw [axisRatio_r_inv, axisRatio, ← sub_div]
  congr 1
  rw [radial, mirror_modulusSq, mirror_re]
  linear_combination -(modulusSq w - 1) * rotation_factor

private theorem radial_cross {w : ℍ} (hw : radial w < 0) :
    0 < radial (mirror ((r : ℍ ≃ᵢ ℍ) w)) := by
  have hs : 0 < s := by positivity
  have hd (v : ℍ) : 0 < modulusSq v + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  have hlt : axisRatio w < axisRatio ((r : ℍ ≃ᵢ ℍ) w) := by
    apply sub_neg.mp
    rw [radial_difference]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs hw) (hd _)
  have he := radial_mirror_difference ((r : ℍ ≃ᵢ ℍ) w)
  change axisRatio ((r : ℍ ≃ᵢ ℍ) w) - axisRatio ((r : ℍ ≃ᵢ ℍ)⁻¹ ((r : ℍ ≃ᵢ ℍ) w)) = _ at he
  rw [IsometryEquiv.inv_apply_self] at he
  have hp' : 0 < s * radial (mirror ((r : ℍ ≃ᵢ ℍ) w)) / (modulusSq ((r : ℍ ≃ᵢ ℍ) w) + 1) := by
    rw [← he]
    exact sub_pos.mpr hlt
  have hp := (div_pos_iff_of_pos_right (hd _)).mp hp'
  exact pos_of_mul_pos_right hp hs.le

theorem eventually_radial {z : ℍ} (hx : 0 < z.re) (hr : radial z = 0) (ho : 0 < outer z) :
    ∀ᶠ w : ℍ in 𝓝 z, radial w ≠ 0 →
      (w : ℂ) ∈ openTriangle ∨ (mirror ((r : ℍ ≃ᵢ ℍ) w) : ℂ) ∈ openTriangle := by
  let k : ℍ → ℍ := mirror ∘ (r : ℍ ≃ᵢ ℍ)
  have hk : Continuous k := mirror_continuous.comp (r : ℍ ≃ᵢ ℍ).continuous
  have hfix : k z = z := by
    change mirror ((r : ℍ ≃ᵢ ℍ) z) = z
    rw [positiveRay_eq_mirror (radial_eq hr).symm, mirror_mirror]
  have hxk : 0 < (UpperHalfPlane.re ∘ k) z := by simpa only [Function.comp_apply, hfix] using hx
  have hok : 0 < (outer ∘ k) z := by simpa only [Function.comp_apply, hfix] using ho
  filter_upwards [continuousAt_const.eventually_lt UpperHalfPlane.continuous_re.continuousAt hx,
    continuousAt_const.eventually_lt continuous_outer.continuousAt ho,
    continuousAt_const.eventually_lt (UpperHalfPlane.continuous_re.comp hk).continuousAt hxk,
    continuousAt_const.eventually_lt (continuous_outer.comp hk).continuousAt hok] with w hw hwo hwk hwko
  intro hne
  rcases hne.lt_or_gt with hn | hp
  · exact Or.inr (openTriangle_of_pos hwk (radial_cross hn) hwko)
  · exact Or.inl (openTriangle_of_pos hw hp hwo)

private theorem outer_cross {w : ℍ} (hw : outer w < 0) :
    0 < outer (mirror ((h : ℍ ≃ᵢ ℍ) w)) := by
  have hs : 0 < u ^ 2 := sq_pos_of_pos u_pos
  have hw' : u ^ 2 < modulusSq w := sub_neg.mp hw
  have hd : 0 < modulusSq w := hs.trans hw'
  have hm : modulusSq ((h : ℍ ≃ᵢ ℍ) w) = (u ^ 2) ^ 2 / modulusSq w := by
    unfold modulusSq
    simp only [halfTurn_formula, Complex.normSq_div, Complex.normSq_neg, map_pow, map_mul,
      Complex.normSq_ofReal, pow_two]
  rw [outer, mirror_modulusSq, hm]
  exact sub_pos.mpr ((div_lt_iff₀ hd).mpr (by
    rw [pow_two]
    exact mul_lt_mul_of_pos_left hw' hs))

theorem eventually_outer {z : ℍ} (hx : 0 < z.re) (hr : 0 < radial z) (ho : outer z = 0) :
    ∀ᶠ w : ℍ in 𝓝 z, outer w ≠ 0 →
      (w : ℂ) ∈ openTriangle ∨ (mirror ((h : ℍ ≃ᵢ ℍ) w) : ℂ) ∈ openTriangle := by
  let k : ℍ → ℍ := mirror ∘ (h : ℍ ≃ᵢ ℍ)
  have hk : Continuous k := mirror_continuous.comp (h : ℍ ≃ᵢ ℍ).continuous
  have hfix : k z = z := by
    change mirror ((h : ℍ ≃ᵢ ℍ) z) = z
    rw [halfTurn_eq_mirror (outer_eq ho), mirror_mirror]
  have hxk : 0 < (UpperHalfPlane.re ∘ k) z := by simpa only [Function.comp_apply, hfix] using hx
  have hrk : 0 < (radial ∘ k) z := by simpa only [Function.comp_apply, hfix] using hr
  filter_upwards [continuousAt_const.eventually_lt UpperHalfPlane.continuous_re.continuousAt hx,
    continuousAt_const.eventually_lt continuous_radial.continuousAt hr,
    continuousAt_const.eventually_lt (UpperHalfPlane.continuous_re.comp hk).continuousAt hxk,
    continuousAt_const.eventually_lt (continuous_radial.comp hk).continuousAt hrk] with w hw hwr hwk hwkr
  intro hne
  rcases hne.lt_or_gt with hn | hp
  · exact Or.inr (openTriangle_of_pos hwk hwkr (outer_cross hn))
  · exact Or.inl (openTriangle_of_pos hw hwr hp)

end Bolza.R2TriangleMap.PairedEdges
