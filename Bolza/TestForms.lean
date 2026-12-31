/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralWitness
public import Bolza.UniformDecrease
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section
noncomputable section
namespace Bolza.TestForms
open scoped InnerProductSpace
variable {U V n : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [AddCommGroup V] [Module ℝ V] [Fintype n] [DecidableEq n]
  (b : OrthonormalBasis n ℝ U) (T : U →ₗ[ℝ] V)

/-- Matrices are pulled back from the stated energy/mass forms and trial functions. -/
def matrix (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Matrix n n ℝ :=
  LinearMap.BilinForm.toMatrix b.toBasis (a.compl₁₂ T T)

theorem matrix_apply (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (i j : n) :
    matrix b T a i j = a (T (b i)) (T (b j)) := by
  simp [matrix]

theorem eval_eq_quadratic (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : U) :
    a (T v) (T v) = SpectralWitness.quadratic (matrix b T a) (b.repr v) := by
  have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b.toBasis
    (a.compl₁₂ T T) v v
  have hrepr : (b.toBasis.repr v : n → ℝ) = (b.repr v : n → ℝ) := by
    funext i
    exact b.coe_toBasis_repr_apply v i
  simpa [SpectralWitness.quadratic, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, matrix, hrepr, dotProduct_comm] using h

theorem matrix_isHermitian (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ v w, a v w = a w v) : (matrix b T a).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, matrix_apply, matrix_apply, star_trivial]
  exact hsym _ _

theorem matrix_sub_smul (K G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ) :
    matrix b T (K - Λ • G) = matrix b T K - Λ • matrix b T G := by
  ext i j
  simp only [matrix_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

theorem trace_deficit (K G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ) :
    (matrix b T K - Λ • matrix b T G).trace =
      ∑ i, (K (T (b i)) (T (b i)) - Λ * G (T (b i)) (T (b i))) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply,
    matrix_apply, smul_eq_mul]

/-- A trace computed from trial functions yields one of those actual functions. -/
theorem trace_form_witness (K G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hK : ∀ v, 0 ≤ K v v) (htrace : (matrix b T K - Λ • matrix b T G).trace < 0) :
    ∃ i, 0 < G (T (b i)) (T (b i)) ∧
      K (T (b i)) (T (b i)) / G (T (b i)) (T (b i)) < Λ := by
  apply UniformDecrease.trace_witness
    (fun i => K (T (b i)) (T (b i))) (fun i => G (T (b i)) (T (b i))) Λ hΛ
    (fun i => hK _)
  rwa [trace_deficit] at htrace

/-- The first-order spectral rate and explicit higher-order form bounds give
an actual unit test, without assuming a negative-deficit witness. -/
theorem cone_form_deficit [Nonempty n]
    (K G L H₂ H₃ H₄ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Λ rate c₂ c₃ c₄ : ℝ)
    (hL : ∀ v w, L v w = L w v)
    (hsmall : ∃ i, (matrix_isHermitian b T L hL).eigenvalues i ≤ -rate)
    (hdecomp : (K - Λ • G).compl₁₂ T T = (L + H₂ + H₃ + H₄).compl₁₂ T T)
    (h₂ : ∀ u, ‖u‖ = 1 → H₂ (T u) (T u) ≤ c₂)
    (h₃ : ∀ u, ‖u‖ = 1 → H₃ (T u) (T u) ≤ c₃)
    (h₄ : ∀ u, ‖u‖ = 1 → H₄ (T u) (T u) ≤ c₄) :
    ∃ u : U, ‖u‖ = 1 ∧ K (T u) (T u) - Λ * G (T u) (T u) ≤ -rate + c₂ + c₃ + c₄ := by
  obtain ⟨e, he, hq⟩ := SpectralWitness.unit_witness (matrix_isHermitian b T L hL) rate hsmall
  let u := b.repr.symm e
  have hu : ‖u‖ = 1 := (b.repr.symm.norm_map e).trans he
  have hLbound : L (T u) (T u) ≤ -rate := by
    rw [eval_eq_quadratic b T L u]
    simpa only [u, LinearIsometryEquiv.apply_symm_apply] using hq
  have hd := congrArg (fun f : U →ₗ[ℝ] U →ₗ[ℝ] ℝ => f u u) hdecomp
  change K (T u) (T u) - Λ * G (T u) (T u) =
    L (T u) (T u) + H₂ (T u) (T u) + H₃ (T u) (T u) + H₄ (T u) (T u) at hd
  exact ⟨u, hu, by linarith [h₂ u hu, h₃ u hu, h₄ u hu]⟩

end Bolza.TestForms
