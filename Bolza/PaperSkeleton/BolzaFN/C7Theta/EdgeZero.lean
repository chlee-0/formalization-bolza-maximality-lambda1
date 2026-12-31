/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.EdgeZero

open Set Topology Complex
open SphereMarking (Ambient Sphere lineHomeomorph)
open BranchTrial (sphereX sphereY sphereZ)

private theorem den_pos (z : ℂ) : 0 < 1 + normSq z := by
  linarith only [BranchTrial.normSq_nonneg z]

private theorem line_mem_iff (z : ℂ) :
    lineHomeomorph (z : OnePoint ℂ) ∈ Matching.edge 0 ↔
      z.re = 0 ∧ z.im ≤ 0 ∧ normSq z ≤ 1 := by
  change (lineHomeomorph (z : OnePoint ℂ) : Ambient) 0 = 0 ∧
    (lineHomeomorph (z : OnePoint ℂ) : Ambient) 1 ≤ 0 ∧
    0 ≤ (lineHomeomorph (z : OnePoint ℂ) : Ambient) 2 ↔ _
  rw [SphereMarking.line_formula]
  change sphereX z = 0 ∧ sphereY z ≤ 0 ∧ 0 ≤ sphereZ z ↔ _
  unfold sphereX sphereY sphereZ
  rw [div_eq_zero_iff, or_iff_left (den_pos z).ne',
    div_le_iff₀ (den_pos z), le_div_iff₀ (den_pos z), zero_mul]
  constructor <;> rintro ⟨hx, hy, hz⟩ <;>
    exact ⟨by linarith only [hx], by linarith only [hy], by linarith only [hz]⟩

/-- In the fixed stereographic marking, edge 01 is precisely the negative
imaginary unit segment. The pole is excluded by the sign of its height. -/
theorem edge_zero_eq :
    Matching.edge 0 =
      (fun r : ℝ => lineHomeomorph ((-(r : ℂ) * I : ℂ) : OnePoint ℂ)) '' Icc 0 1 := by
  ext p
  constructor
  · obtain ⟨q, rfl⟩ := lineHomeomorph.surjective p
    induction q using OnePoint.rec with
    | infty =>
      intro hp
      have hz : 0 ≤ (lineHomeomorph OnePoint.infty : Ambient) 2 := hp.2.2
      rw [SphereMarking.line_infinity] at hz
      norm_num [SphereMarking.pole, SphereMarking.axis, PiLp.neg_apply, PiLp.single_apply,
        Pi.single_apply] at hz
    | coe z =>
      intro hp
      obtain ⟨hx, hy, hz⟩ := (line_mem_iff z).mp hp
      have hr : 0 ≤ -z.im := neg_nonneg.mpr hy
      have hs : (-z.im) ^ 2 ≤ (1 : ℝ) ^ 2 := by
        rw [Complex.normSq_apply, hx] at hz
        nlinarith only [hz]
      refine ⟨-z.im, ⟨hr, (sq_le_sq₀ hr zero_le_one).mp hs⟩, ?_⟩
      apply congrArg lineHomeomorph
      apply congrArg ((↑) : ℂ → OnePoint ℂ)
      exact Complex.ext (by simp [Complex.mul_re, hx]) (by simp [Complex.mul_im])
  · rintro ⟨r, hr, rfl⟩
    apply (line_mem_iff _).mpr
    have hre : (-(r : ℂ) * I).re = 0 := by simp [Complex.mul_re]
    have him : (-(r : ℂ) * I).im = -r := by simp [Complex.mul_im]
    rw [Complex.normSq_apply, hre, him]
    refine ⟨rfl, neg_nonpos.mpr hr.1, ?_⟩
    nlinarith only [(sq_le_sq₀ hr.1 zero_le_one).mpr hr.2]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.EdgeZero
