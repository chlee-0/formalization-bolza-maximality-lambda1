/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftInvariance
public import Bolza.SpectralTrace.NativeDeckLiftSphereHolomorphic
public import Bolza.R2EOctagonBelyiSide.SphereAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Normalize at a marked point by an invariant-preserving holomorphic map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftSphereNormalizer

open Set Topology Complex
open scoped ContDiff Manifold
open BranchProjection (inversion inversion_coe inversion_infty)
open R2EOctagonBelyiSide.SphereAffine
open R2EOctagonBelyiSide.SphereReciprocal (reciprocal reciprocal_infty reciprocal_zero reciprocal_coe)
open NativeDeckLiftCoordinates (cycleSphere)
open NativeDeckLiftInvariance (sphereInvariant_cycle sphereInvariant_eq_of_fourth_power)
open NativeDeckLiftSphereHolomorphic (branchPoints)
open BolzaTriangleGeometryInvariant
open BolzaTriangleGeometryInvariantRoots (denominator_ne_zero)
open ThinPartOctahedralRamification (D)
open ThinPartVertexDensityFactor (E)

theorem sphereInvariant_eq_infty_iff (z : OnePoint ℂ) :
    sphereInvariant z = OnePoint.infty ↔ z ∈ branchPoints := by
  induction z using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inl rfl, fun _ => sphereInvariant_infty⟩
  | coe z =>
    have hb : (z : OnePoint ℂ) ∈ branchPoints ↔ z = 0 ∨ z ^ 4 = 1 := by
      constructor
      · rintro (hi | ⟨x, hx, hv⟩)
        · exact (OnePoint.coe_ne_infty z hi).elim
        · rwa [OnePoint.coe_eq_coe.mp hx]
      · exact fun h => Or.inr ⟨z, rfl, h⟩
    rw [hb]
    by_cases hD : D z = 0
    · constructor
      · intro _
        by_contra! h
        exact denominator_ne_zero h.1 h.2 hD
      · intro _
        exact sphereInvariant_at_pole hD
    · constructor
      · rw [sphereInvariant_at_finite hD]
        exact fun h => (OnePoint.coe_ne_infty _ h).elim
      · rintro (rfl | h4)
        · exact (hD (by norm_num [D])).elim
        · exact (hD (by simp [D, E, h4])).elim

theorem reciprocal_eq_inversion (z : OnePoint ℂ) : reciprocal z = inversion z := by
  induction z using OnePoint.rec with
  | infty => rw [reciprocal_infty, inversion_infty]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, reciprocal_zero, inversion_coe, if_pos rfl]
    · rw [reciprocal_coe hz, inversion_coe, if_neg hz]

def cycleAut : SphereAut :=
  ((affineAut 1 I one_ne_zero).trans reciprocalAut).trans
    (affineAut (2 * I) (-1) (mul_ne_zero (by norm_num) I_ne_zero))

theorem cycleAut_apply (z : OnePoint ℂ) : cycleAut z = cycleSphere z := by
  change affine (2 * I) (-1) _ (reciprocal (affine 1 I one_ne_zero z)) = _
  induction z using OnePoint.rec with
  | infty =>
    rw [affine_infty, reciprocal_infty, affine_coe]
    change ((2 * I * 0 + -1 : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ)
    simp
  | coe z =>
    rw [affine_coe, one_mul]
    change affine (2 * I) (-1) _ (reciprocal ((z + I : ℂ) : OnePoint ℂ)) =
      if z + I = 0 then OnePoint.infty else (((-z + I) / (z + I) : ℂ) : OnePoint ℂ)
    by_cases h : z + I = 0
    · rw [h, reciprocal_zero, affine_infty, if_pos rfl]
    · rw [reciprocal_coe h, affine_coe, if_neg h, OnePoint.coe_eq_coe]
      field_simp [h] <;> ring

theorem sphereInvariant_scale {a : ℂ} (ha : a ≠ 0) (h4 : a ^ 4 = 1) (z : OnePoint ℂ) :
    sphereInvariant (affine a 0 ha z) = sphereInvariant z := by
  induction z using OnePoint.rec with
  | infty => rw [affine_infty]
  | coe z =>
    rw [affine_coe, add_zero]
    apply sphereInvariant_eq_of_fourth_power
    rw [mul_pow, h4, one_mul]

theorem exists_normalizer_at_mark (z : OnePoint ℂ) (hz : z ∈ branchPoints) :
    ∃ d : SphereAut, d z = OnePoint.infty ∧ ∀ w, sphereInvariant (d w) = sphereInvariant w := by
  rcases hz with he | ⟨x, he, h0 | h4⟩
  · subst z
    exact ⟨Diffeomorph.refl _ _ _, rfl, fun _ => rfl⟩
  · subst z
    subst x
    refine ⟨reciprocalAut, reciprocal_zero, fun w => ?_⟩
    change sphereInvariant (reciprocal w) = _
    rw [reciprocal_eq_inversion, sphereInvariant_inversion]
  · subst z
    have hx : x ≠ 0 := fun h => by simp [h] at h4
    have hi : (-I) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      have hs : (-I) ^ 2 = -1 := by linear_combination I_sq
      rw [hs]
      norm_num
    let a := -I / x
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr I_ne_zero) hx
    have ha4 : a ^ 4 = 1 := by rw [show a = -I / x from rfl, div_pow, hi, h4, div_one]
    refine ⟨(affineAut a 0 ha).trans cycleAut, ?_, fun w => ?_⟩
    · change cycleAut (affine a 0 ha (x : OnePoint ℂ)) = OnePoint.infty
      rw [affine_coe, add_zero, show a * x = -I from div_mul_cancel₀ _ hx, cycleAut_apply]
      change (if -I + I = 0 then OnePoint.infty else _) = OnePoint.infty
      rw [if_pos (neg_add_cancel I)]
    · change sphereInvariant (cycleAut (affine a 0 ha w)) = sphereInvariant w
      rw [cycleAut_apply, sphereInvariant_cycle, sphereInvariant_scale ha ha4]

end Bolza.SpectralTrace.NativeDeckLiftSphereNormalizer
