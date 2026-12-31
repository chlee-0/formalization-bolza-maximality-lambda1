/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Real.Basic

/-! Linear maps with signed coordinate rows and their inverse basis laws. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRowsLinear

/-- The signed row action v ↦ (i ↦ s i * v (p i)). -/
def rowEquiv (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v i := s i * v (p i)
  invFun v j := s (p.symm j) * v (p.symm j)
  left_inv v := by
    funext j
    change s (p.symm j) * (s (p.symm j) * v (p (p.symm j))) = v j
    rw [Equiv.apply_symm_apply, ← mul_assoc, ← pow_two, hs, one_mul]
  right_inv v := by
    funext i
    change s i * (s (p.symm (p i)) * v (p.symm (p i))) = v i
    rw [Equiv.symm_apply_apply, ← mul_assoc, ← pow_two, hs, one_mul]
  map_add' u v := by
    funext i
    exact mul_add (s i) (u (p i)) (v (p i))
  map_smul' a v := by
    funext i
    change s i * (a * v (p i)) = a * (s i * v (p i))
    exact mul_left_comm _ _ _

theorem rowEquiv_symm_basis (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (i : Fin 3) :
    (rowEquiv p s hs).symm (Pi.basisFun ℝ (Fin 3) i) =
      s i • Pi.basisFun ℝ (Fin 3) (p i) := by
  funext j
  change s (p.symm j) * Pi.basisFun ℝ (Fin 3) i (p.symm j) =
    (s i • Pi.basisFun ℝ (Fin 3) (p i)) j
  by_cases h : j = p i
  · subst j
    simp [Pi.single_apply, smul_eq_mul]
  · have h' : p.symm j ≠ i := fun he => h (by simpa only [Equiv.apply_symm_apply] using congrArg p he)
    simp [Pi.single_apply, h, Ne.symm h, h', Ne.symm h', smul_eq_mul]

end Bolza.SpectralTrace.NativeOctahedralRowsLinear
