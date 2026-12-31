/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralWitness
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Bolza.SpectralWitness
open Matrix Unitary

/-- Trace is invariant under the actual spectral conjugation supplied by Mathlib. -/
theorem trace_square_eq_sum_eigenvalues_sq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (B * B).trace = ∑ i, hB.eigenvalues i ^ 2 := by
  let D : Matrix n n ℝ := Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
  let φ := conjStarAlgAut ℝ _ hB.eigenvectorUnitary
  have hc (M : Matrix n n ℝ) : (φ M).trace = M.trace := by
    dsimp [φ]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  calc
    _ = (φ D * φ D).trace :=
      congrArg (fun A : Matrix n n ℝ => (A * A).trace) hB.spectral_theorem
    _ = (φ (D * D)).trace := by rw [map_mul]
    _ = (D * D).trace := hc _
    _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]

/-- The extremal trace-free triple is (-r,-r,2r). Eigenvalues are counted with
multiplicity: this lemma is about exactly three slots, not distinct levels. -/
theorem triple_rate (ev : Fin 3 → ℝ) (r : ℝ)
    (htrace : ∑ i, ev i = 0) (hsize : 6 * r ^ 2 ≤ ∑ i, ev i ^ 2) :
    ∃ i, ev i ≤ -r := by
  by_contra hn
  have hg (i : Fin 3) : -r < ev i := lt_of_not_ge (fun hi => hn ⟨i, hi⟩)
  have hp (i j : Fin 3) : 0 < (ev i + r) * (ev j + r) :=
    mul_pos (by linarith [hg i]) (by linarith [hg j])
  have hs : ev 0 + ev 1 + ev 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using htrace
  have he : 6 * r ^ 2 ≤ ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsize
  have hm : r * (ev 0 + ev 1 + ev 2) = 0 := by rw [hs, mul_zero]
  have hsq : (ev 0 + ev 1 + ev 2) ^ 2 = 0 := by rw [hs]; norm_num
  nlinarith only [he, hm, hsq, hp 0 1, hp 1 2, hp 2 0]

/-- The first-order cone rate follows from trace and a second spectral moment. -/
theorem eigenvalue_le_of_moments {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsHermitian)
    (r : ℝ) (htrace : B.trace = 0) (hsize : 6 * r ^ 2 ≤ (B * B).trace) :
    ∃ i, hB.eigenvalues i ≤ -r := by
  apply triple_rate hB.eigenvalues r
  · simpa [hB.trace_eq_sum_eigenvalues] using htrace
  · simpa only [trace_square_eq_sum_eigenvalues_sq hB] using hsize

theorem unit_witness_of_moments {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsHermitian)
    (r : ℝ) (htrace : B.trace = 0) (hsize : 6 * r ^ 2 ≤ (B * B).trace) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ quadratic B e ≤ -r :=
  unit_witness hB r (eigenvalue_le_of_moments hB r htrace hsize)

/-- The source's 1/sqrt(3) factor, conditional on the actual splitting matrix's
trace and quadratic moment. The group/surface adapter must establish those inputs. -/
theorem eigenvalue_le_beta {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsHermitian)
    (β Y : ℝ) (htrace : B.trace = 0) (hsize : 2 * β ^ 2 * Y ^ 2 ≤ (B * B).trace) :
    ∃ i, hB.eigenvalues i ≤ -((|β| / Real.sqrt 3) * Y) := by
  apply eigenvalue_le_of_moments hB _ htrace
  have hr : 6 * ((|β| / Real.sqrt 3) * Y) ^ 2 = 2 * β ^ 2 * Y ^ 2 := by
    rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    ring
  rw [hr]
  exact hsize

def sharpTriple (i : Fin 3) : ℝ := if i = 2 then 2 else -1

theorem sharp_triple_rate : ∃ i, sharpTriple i ≤ -(1 : ℝ) := by
  apply triple_rate sharpTriple 1 <;> norm_num [sharpTriple, Fin.sum_univ_succ]

/-- Nonzero diagonal matrix attaining equality in the trace-free rate. -/
theorem sharp_matrix_witness : ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧
    quadratic (Matrix.diagonal sharpTriple) e ≤ -(1 : ℝ) := by
  apply unit_witness_of_moments (Matrix.isHermitian_diagonal sharpTriple) 1
  · norm_num [Matrix.trace_diagonal, sharpTriple, Fin.sum_univ_succ]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    norm_num [sharpTriple, Fin.sum_univ_succ]

end Bolza.SpectralWitness
