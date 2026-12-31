/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SmallRepresentation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Basic

/-! A stable plane of a norm-preserving real representation as a unitary representation of degree two. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.PlaneFrame

open Module
open scoped Matrix InnerProductSpace ComplexConjugate
open SmallRepresentation (Stable)

variable {D W : Type*} [Group D] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (U : Representation ℝ D W) (S : Submodule ℝ W) (hS : ∀ d, Stable S (U d))

/-- The representation on the stable subspace. -/
def restricted : D →* Module.End ℝ S where
  toFun d := (hS d).act
  map_one' := by ext w; simp
  map_mul' d g := by ext w; simp

/-- An orthonormal basis of the plane gives a unitary representation with the same traces, and the inverse action on the basis has
the rows of its matrices as coefficients. -/
theorem exists_unitary (hU : ∀ d x y, ⟪U d x, U d y⟫_ℝ = ⟪x, y⟫_ℝ) (hd : finrank ℝ S = 2) :
    ∃ (b : Fin 2 → W) (R : D → Matrix (Fin 2) (Fin 2) ℝ) (χ : D →* Matrix.unitaryGroup (Fin 2) ℂ),
      Orthonormal ℝ b ∧ (∀ i, b i ∈ S) ∧ (∀ d, (χ d).val = (R d).map Complex.ofReal) ∧
      (∀ d j, U d⁻¹ (b j) = ∑ i, R d j i • b i) ∧
      ∀ d, (χ d).val.trace = ((LinearMap.trace ℝ S (restricted U S hS d) : ℝ) : ℂ) := by
  have : FiniteDimensional ℝ S := FiniteDimensional.of_finrank_pos (by omega)
  let B : OrthonormalBasis (Fin 2) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hd)
  let m := LinearMap.toMatrixAlgEquiv B.toBasis
  let R (d : D) : Matrix (Fin 2) (Fin 2) ℝ := m (restricted U S hS d)
  have entry (d : D) (i j : Fin 2) : R d i j = ⟪(B i : W), U d (B j)⟫_ℝ := by
    change LinearMap.toMatrixAlgEquiv B.toBasis (restricted U S hS d) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rfl
  have hinv (d : D) : R d⁻¹ = (R d)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, entry, entry, ← hU d, real_inner_comm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have hmul (d g : D) : R (d * g) = R d * R g := by simp only [R, map_mul]
  have hone : R 1 = 1 := by simp only [R, map_one]
  let C := Complex.ofRealHom.mapMatrix (m := Fin 2)
  have hstar (d : D) : star (C (R d)) = C (R d⁻¹) := by
    rw [hinv]
    ext i j
    simp [C, Matrix.star_apply]
  let χ : D →* Matrix.unitaryGroup (Fin 2) ℂ :=
    { toFun := fun d => ⟨C (R d), Matrix.mem_unitaryGroup_iff.mpr (by
        rw [hstar, ← map_mul, ← hmul, mul_inv_cancel, hone, map_one])⟩
      map_one' := Subtype.ext (by change C (R 1) = 1; rw [hone, map_one])
      map_mul' := fun d g => Subtype.ext (by change C (R (d * g)) = C (R d) * C (R g); rw [hmul, map_mul]) }
  refine ⟨fun i => (B i : W), R, χ, ?_, fun i => (B i).2, fun d => rfl, fun d j => ?_, fun d => ?_⟩
  · exact B.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  · have h := B.sum_repr (restricted U S hS d⁻¹ (B j))
    have h' := congrArg (Subtype.val : S → W) h
    rw [Submodule.coe_sum] at h'
    refine Eq.trans h'.symm (Finset.sum_congr rfl fun i _ => ?_)
    change (B.repr (restricted U S hS d⁻¹ (B j)) i) • (B i : W) = _
    congr 1
    rw [B.repr_apply_apply]
    have := entry d⁻¹ i j
    rw [hinv] at this
    exact this.symm
  · rw [LinearMap.trace_eq_matrix_trace ℝ B.toBasis]
    change (C (R d)).trace = ((R d).trace : ℂ)
    simp [C, Matrix.trace]

end Bolza.SpectralTrace.PlaneFrame

#print axioms Bolza.SpectralTrace.PlaneFrame.exists_unitary
