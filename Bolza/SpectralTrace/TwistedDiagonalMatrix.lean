/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TwistedDiagonalMatrix

open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

variable {ι : Type*}

/-- The matrix (v w^*) in an orthonormal basis of the complex fiber. -/
def rankOne (v w : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (fun i => v i) (fun j => conj (w j))

variable [Fintype ι]

/-- The diagonal rank-one trace is the squared Hermitian fiber norm. -/
theorem trace_rankOne (v : EuclideanSpace ℂ ι) :
    Matrix.trace (rankOne v v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) v, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, rankOne, Matrix.vecMulVec_apply,
    Complex.mul_conj', Complex.ofReal_pow]

/-- The trace is bounded in the elementwise supremum norm. -/
theorem norm_trace_le (A : Matrix ι ι ℂ) :
    ‖Matrix.trace A‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  calc
    ‖Matrix.trace A‖ ≤ ∑ i : ι, ‖A i i‖ := by
      simpa only [Matrix.trace, Matrix.diag_apply] using
        (norm_sum_le Finset.univ (fun i : ι => A i i))
    _ ≤ ∑ _i : ι, ‖A‖ :=
      Finset.sum_le_sum fun i _ => Matrix.norm_entry_le_entrywise_sup_norm A (i := i) (j := i)
    _ = (Fintype.card ι : ℝ) * ‖A‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Matrix series can be traced term by term at a fixed point. -/
theorem hasSum_trace {J : Type*} {A : J → Matrix ι ι ℂ} {K : Matrix ι ι ℂ}
    (h : HasSum A K) :
    HasSum (fun j => Matrix.trace (A j)) (Matrix.trace K) := by
  have hc : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) :=
    continuous_id.matrix_trace
  exact h.map (Matrix.traceAddMonoidHom ι ℂ) hc

end Bolza.SpectralTrace.TwistedDiagonalMatrix
