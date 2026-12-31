/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineDomain

open Set Topology Complex
open SphereMarking (lineHomeomorph Ambient)
open Matching (edge edge_endpoints)

def domain : Set ℂ := {z | lineHomeomorph (z : OnePoint ℂ) ∈ SlitComplement.uncut}

theorem not_on_edge {z : ℂ} (hz : z ∈ domain) (i : Fin 3) :
    lineHomeomorph (z : OnePoint ℂ) ∉ edge i :=
  fun he => hz (mem_iUnion.mpr ⟨i, he⟩)

theorem ne_neg_I {z : ℂ} (hz : z ∈ domain) : z ≠ -I := by
  rintro rfl
  apply not_on_edge hz 0
  exact (edge_endpoints 0).2

theorem ne_I {z : ℂ} (hz : z ∈ domain) : z ≠ I := by
  rintro rfl
  apply not_on_edge hz 2
  exact (edge_endpoints 2).1

theorem infinity_on_edge : lineHomeomorph (OnePoint.infty : OnePoint ℂ) ∈ edge 1 :=
  (edge_endpoints 1).2

private theorem den_pos (z : ℂ) : 0 < 1 + normSq z := by
  linarith only [BranchTrial.normSq_nonneg z]

theorem on_edge_one {z : ℂ} (hIm : z.im = 0) (hNorm : 1 ≤ normSq z) (hRe : 0 ≤ z.re) :
    lineHomeomorph (z : OnePoint ℂ) ∈ edge 1 := by
  change (lineHomeomorph (z : OnePoint ℂ) : Ambient) 1 = 0 ∧
    (lineHomeomorph (z : OnePoint ℂ) : Ambient) 2 ≤ 0 ∧
    0 ≤ (lineHomeomorph (z : OnePoint ℂ) : Ambient) 0
  rw [SphereMarking.line_formula]
  change BranchTrial.sphereY z = 0 ∧ BranchTrial.sphereZ z ≤ 0 ∧ 0 ≤ BranchTrial.sphereX z
  unfold BranchTrial.sphereY BranchTrial.sphereZ BranchTrial.sphereX
  exact ⟨by rw [hIm, mul_zero, zero_div],
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hNorm) (den_pos z).le,
    div_nonneg (mul_nonneg (by norm_num) hRe) (den_pos z).le⟩

theorem on_edge_two {z : ℂ} (hNorm : normSq z = 1) (hRe : z.re ≤ 0) (hIm : 0 ≤ z.im) :
    lineHomeomorph (z : OnePoint ℂ) ∈ edge 2 := by
  change (lineHomeomorph (z : OnePoint ℂ) : Ambient) 2 = 0 ∧
    (lineHomeomorph (z : OnePoint ℂ) : Ambient) 0 ≤ 0 ∧
    0 ≤ (lineHomeomorph (z : OnePoint ℂ) : Ambient) 1
  rw [SphereMarking.line_formula]
  change BranchTrial.sphereZ z = 0 ∧ BranchTrial.sphereX z ≤ 0 ∧ 0 ≤ BranchTrial.sphereY z
  unfold BranchTrial.sphereZ BranchTrial.sphereX BranchTrial.sphereY
  exact ⟨by rw [hNorm, sub_self, zero_div],
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hRe) (den_pos z).le,
    div_nonneg (mul_nonneg (by norm_num) hIm) (den_pos z).le⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineDomain
