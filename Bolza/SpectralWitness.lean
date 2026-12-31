/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Bolza.SpectralWitness
open scoped InnerProductSpace
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {B : Matrix n n ℝ} (hB : B.IsHermitian)

/-- The real quadratic pairing; no matrix norm is implicit in this definition. -/
def quadratic (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) : ℝ :=
  ⟪v, A.toEuclideanLin v⟫_ℝ

theorem exists_bottom_index : ∃ i : n, ∀ j, hB.eigenvalues i ≤ hB.eigenvalues j := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ hB.eigenvalues
    (Set.toFinite _) Set.univ_nonempty
  exact ⟨i, fun j => hi j (Set.mem_univ j)⟩

def bottomIndex : n := Classical.choose (exists_bottom_index hB)
def bottomValue : ℝ := hB.eigenvalues (bottomIndex hB)
def bottomVector : EuclideanSpace ℝ n := hB.eigenvectorBasis (bottomIndex hB)

theorem bottomValue_le (j : n) : bottomValue hB ≤ hB.eigenvalues j :=
  Classical.choose_spec (exists_bottom_index hB) j

theorem bottomVector_norm : ‖bottomVector hB‖ = 1 :=
  hB.eigenvectorBasis.norm_eq_one _

theorem bottomVector_eigen :
    B.toEuclideanLin (bottomVector hB) = bottomValue hB • bottomVector hB := by
  apply WithLp.ofLp_injective
  exact hB.mulVec_eigenvectorBasis (bottomIndex hB)

theorem bottomVector_quadratic : quadratic B (bottomVector hB) = bottomValue hB := by
  rw [quadratic, bottomVector_eigen, inner_smul_right, real_inner_self_eq_norm_sq,
    bottomVector_norm, one_pow, mul_one]

/-- A spectral rate bound produces a unit test vector, rather than assuming that vector. -/
theorem unit_witness (b : ℝ) (hsmall : ∃ i, hB.eigenvalues i ≤ -b) :
    ∃ e : EuclideanSpace ℝ n, ‖e‖ = 1 ∧ quadratic B e ≤ -b := by
  obtain ⟨i, hi⟩ := hsmall
  exact ⟨bottomVector hB, bottomVector_norm hB,
    (bottomVector_quadratic hB).le.trans ((bottomValue_le hB i).trans hi)⟩

end Bolza.SpectralWitness
