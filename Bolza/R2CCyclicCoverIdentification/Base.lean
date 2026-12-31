/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Bolza.R2CCyclicCoverIdentification.Base

/-- The affine base of the cover, with the two finite marked values removed. -/
def puncturedPlane : Set ℂ := {t | t ≠ 0 ∧ t ≠ 1}

abbrev U := ↥puncturedPlane

theorem sub_one_ne_zero (t : U) : (t : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr t.property.2

def radicand (t : U) : ℂ := (t : ℂ) * ((t : ℂ) - 1) ^ 4

theorem radicand_ne_zero (t : U) : radicand t ≠ 0 :=
  mul_ne_zero t.property.1 (pow_ne_zero 4 (sub_one_ne_zero t))

theorem radicand_continuous : Continuous radicand :=
  continuous_subtypeVal.mul ((continuous_subtypeVal.sub continuous_const).pow 4)

/-- The cyclic model with the subspace topology from `U × ℂ`. -/
abbrev Z := {p : U × ℂ // p.2 ^ 8 = radicand p.1}

def projection (z : Z) : U := z.val.1

theorem projection_continuous : Continuous projection :=
  continuous_fst.comp continuous_subtypeVal

end Bolza.R2CCyclicCoverIdentification.Base
