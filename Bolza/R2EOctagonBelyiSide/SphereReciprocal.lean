/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SphereGeneratorAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The reciprocal coordinate switch on the literal one-point sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SphereReciprocal

open Topology
open Bolza.SphereMarking (Ambient lineHomeomorph line_formula line_infinity pole axis)
open Bolza.SphereGeneratorAction (ambient sphereAction)

def reciprocal : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  lineHomeomorph.trans ((sphereAction .reciprocal).trans lineHomeomorph.symm)

private theorem reciprocal_line (q : OnePoint ℂ) :
    (lineHomeomorph (reciprocal q) : Ambient) = ambient .reciprocal (lineHomeomorph q : Ambient) := by
  change ((lineHomeomorph (lineHomeomorph.symm (sphereAction .reciprocal (lineHomeomorph q)))) :
    Ambient) = _
  rw [lineHomeomorph.apply_symm_apply] <;> rfl

theorem reciprocal_zero : reciprocal ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  apply lineHomeomorph.injective
  apply Subtype.ext
  rw [reciprocal_line, line_infinity, line_formula]
  ext j
  fin_cases j <;>
    norm_num [ambient, pole, axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]

theorem reciprocal_infty : reciprocal OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := by
  apply lineHomeomorph.injective
  apply Subtype.ext
  rw [reciprocal_line, line_infinity, line_formula]
  ext j
  fin_cases j <;>
    norm_num [ambient, pole, axis, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, Complex.normSq]

theorem reciprocal_coe {z : ℂ} (hz : z ≠ 0) :
    reciprocal (z : OnePoint ℂ) = ((1 / z : ℂ) : OnePoint ℂ) := by
  apply lineHomeomorph.injective
  apply Subtype.ext
  rw [reciprocal_line, line_formula, line_formula]
  obtain ⟨hX, hY, hZ⟩ := InfinityChart.sphere_inversion z hz
  ext j
  fin_cases j
  · simpa [ambient] using hX.symm
  · simpa [ambient] using hY.symm
  · simpa [ambient] using hZ.symm

theorem reciprocal_involutive : Function.Involutive reciprocal := by
  intro q
  apply lineHomeomorph.injective
  apply Subtype.ext
  rw [reciprocal_line, reciprocal_line]
  ext j
  fin_cases j <;> simp [ambient]

theorem reciprocal_symm : (reciprocal.symm : OnePoint ℂ → OnePoint ℂ) = reciprocal := by
  funext q
  apply reciprocal.injective
  rw [reciprocal.apply_symm_apply]
  exact (reciprocal_involutive q).symm

end Bolza.R2EOctagonBelyiSide.SphereReciprocal
