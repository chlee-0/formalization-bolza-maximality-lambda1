/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SphereAffine

/-! The exact holomorphic normalization of three distinct sphere points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SphereMarking

open Topology
open Bolza.R2EOctagonBelyiSide.SphereAffine
open Bolza.R2EOctagonBelyiSide.SphereReciprocal

private theorem exists_send_infty (q : OnePoint ℂ) :
    ∃ e : SphereAut, e q = OnePoint.infty := by
  induction q using OnePoint.rec with
  | infty => exact ⟨affineAut 1 0 one_ne_zero, affine_infty 1 0 one_ne_zero⟩
  | coe z =>
    refine ⟨(affineAut 1 (-z) one_ne_zero).trans reciprocalAut, ?_⟩
    change reciprocal (affine 1 (-z) one_ne_zero (z : OnePoint ℂ)) = OnePoint.infty
    rw [affine_coe, one_mul, add_neg_cancel, reciprocal_zero]

/-- Postcompose with a conformal sphere automorphism sending the marks to 0, 1 and infinity. -/
theorem exists_mark_three (p q v : OnePoint ℂ) (hpq : p ≠ q) (hpv : p ≠ v) (hqv : q ≠ v) :
    ∃ e : SphereAut, e p = ((0 : ℂ) : OnePoint ℂ) ∧
      e q = ((1 : ℂ) : OnePoint ℂ) ∧ e v = OnePoint.infty := by
  obtain ⟨d, hv⟩ := exists_send_infty v
  have hdp : d p ≠ OnePoint.infty := fun he => hpv (d.injective (he.trans hv.symm))
  have hdq : d q ≠ OnePoint.infty := fun he => hqv (d.injective (he.trans hv.symm))
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hdp
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hdq
  have hxy : x ≠ y := by
    intro he
    exact hpq (d.injective (hx.symm.trans ((congrArg ((↑) : ℂ → OnePoint ℂ) he).trans hy)))
  have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let a := (y - x)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hdiff
  refine ⟨d.trans (affineAut a (-(a * x)) ha), ?_, ?_, ?_⟩
  · change affine a (-(a * x)) ha (d p) = _
    rw [← hx, affine_coe, add_neg_cancel]
  · change affine a (-(a * x)) ha (d q) = _
    rw [← hy, affine_coe, OnePoint.coe_eq_coe, ← sub_eq_add_neg, ← mul_sub]
    exact inv_mul_cancel₀ hdiff
  · change affine a (-(a * x)) ha (d v) = OnePoint.infty
    rw [hv, affine_infty]

end Bolza.R2EOctagonBelyiSide.SphereMarking
