/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! The opposite-side half-turn interchanges the two halves of the outer arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SideHalfTurn

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open Bolza.R2AOctagonGenerators.MatrixBase (H u uInv coe_H u_mul_uInv uInv_eq_inv)
open Bolza.R2EOctagonBelyiSide.Action (h)
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

theorem halfTurn_formula (z : ℍ) :
    ((h : ℍ ≃ᵢ ℍ) z : ℂ) = -((u : ℂ) ^ 2) / (z : ℂ) := by
  have hu : 0 < u := zero_lt_one.trans one_lt_u
  have hi : (uInv : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (uInv_eq_inv ▸ inv_ne_zero hu.ne')
  have hmul : (u : ℂ) * (uInv : ℂ) = 1 := by exact_mod_cast u_mul_uInv
  have hf : (nativeSL2 H z : ℂ) = -(u : ℂ) / ((uInv : ℂ) * (z : ℂ)) := by
    rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [Algebra.algebraMap_self_apply, coe_H]
  change (nativeSL2 H z : ℂ) = _
  rw [hf]
  apply (div_eq_div_iff (mul_ne_zero hi z.ne_zero) z.ne_zero).mpr
  linear_combination (u : ℂ) * (z : ℂ) * hmul

theorem halfTurn_on_side (z : ℍ) (hz : Complex.normSq (z : ℂ) = u ^ 2) :
    ((h : ℍ ≃ᵢ ℍ) z : ℂ) = -conj (z : ℂ) := by
  rw [halfTurn_formula]
  apply (div_eq_iff z.ne_zero).mpr
  have hn : ‖(z : ℂ)‖ ^ 2 = u ^ 2 := (Complex.normSq_eq_norm_sq _).symm.trans hz
  have hc : ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ 2 = (u : ℂ) ^ 2 := by exact_mod_cast hn
  rw [neg_mul, Complex.conj_mul', hc]

theorem halfTurn_side_coordinates (z : ℍ) (hz : Complex.normSq (z : ℂ) = u ^ 2) :
    ((h : ℍ ≃ᵢ ℍ) z).re = -z.re ∧ ((h : ℍ ≃ᵢ ℍ) z).im = z.im := by
  have hf := halfTurn_on_side z hz
  constructor
  · simpa only [UpperHalfPlane.coe_re, Complex.neg_re, Complex.conj_re]
      using congrArg Complex.re hf
  · simpa only [UpperHalfPlane.coe_im, Complex.neg_im, Complex.conj_im, neg_neg]
      using congrArg Complex.im hf

end Bolza.R2EOctagonBelyiSide.SideHalfTurn
