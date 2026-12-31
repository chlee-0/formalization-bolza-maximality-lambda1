/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion
import Bolza.SpectralTrace.SigmaCapClassesElliptic
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineScalarTwist

open TauCeti
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryPresentation (nativePresentation)
open SigmaCapClassesElliptic (coneRotation)
open scoped Matrix

private theorem scalar_cases (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1)
    (γ : orientedGroup) : χ γ = 1 ∨ χ γ = -1 := by
  have h := hχ γ
  rw [Real.norm_eq_abs] at h
  by_cases h0 : 0 ≤ χ γ
  · exact Or.inl ((abs_of_nonneg h0).symm.trans h)
  · rw [abs_of_neg (lt_of_not_ge h0)] at h
    exact Or.inr (by linarith)

/-- The real character on the native cone generators is fixed by
its value at the order-eight cone. -/
theorem cone_values (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1) (i : Fin 3) :
    χ (coneRotation i) = ![χ (coneRotation 0), 1, χ (coneRotation 0)] i := by
  have hy : coneRotation 1 ^ 3 = 1 := by
    change nativePresentation (TriangleGroup.y 8 3 2) ^ 3 = 1
    rw [← map_pow, TriangleGroup.y_pow, map_one]
  have hprod : coneRotation 2 * coneRotation 1 * coneRotation 0 = 1 := by
    change nativePresentation (TriangleGroup.z 8 3 2) * nativePresentation (TriangleGroup.y 8 3 2) *
      nativePresentation (TriangleGroup.x 8 3 2) = 1
    rw [← map_mul, ← map_mul, TriangleGroup.z_mul_y_mul_x, map_one]
  obtain ⟨hOne, hEq⟩ := LineExclusion.character_values χ (scalar_cases χ hχ) hy hprod
  fin_cases i
  · rfl
  · exact hOne
  · exact hEq.symm

/-- A character taking value one on the order-eight cone is trivial
on the actual oriented group. -/
theorem trivial_of_cone_value (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1)
    (hx : χ (coneRotation 0) = 1) (γ : orientedGroup) : χ γ = 1 := by
  have hgen : χ.comp nativePresentation.toMonoidHom = 1 := by
    apply TriangleGroup.hom_ext
    · exact hx
    · exact cone_values χ hχ 1
  obtain ⟨g, rfl⟩ := nativePresentation.surjective γ
  exact DFunLike.congr_fun hgen g

/-- Let the scalar character act on each coordinate of the three-dimensional
unitary space used by the existing triangle cap. -/
def twist (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1) :
    orientedGroup →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun γ := ⟨(χ γ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ),
    Matrix.mem_unitaryGroup_iff.mpr (by
      rcases scalar_cases χ hχ γ with h | h <;> simp [h])⟩
  map_one' := by
    apply Subtype.ext
    simp only [Matrix.UnitaryGroup.one_val, map_one, Complex.ofReal_one, one_smul]
  map_mul' γ δ := by
    apply Subtype.ext
    change (χ (γ * δ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      ((χ γ : ℂ) • 1) * ((χ δ : ℂ) • 1)
    simp only [map_mul, Complex.ofReal_mul, Matrix.mul_smul, mul_one, smul_smul]
    rw [mul_comm (χ γ : ℂ) (χ δ : ℂ)]

/-- Each cone trace has the form used in the scalar orbital cap. -/
theorem trace_cone (χ : orientedGroup →* ℝ) (hχ : ∀ γ, ‖χ γ‖ = 1)
    (i : Fin 3) (n : ℕ) :
    Matrix.trace ((twist χ hχ) (coneRotation i ^ n)).val =
      3 * (![↑(χ (coneRotation 0)), 1, ↑(χ (coneRotation 0))] i) ^ n := by
  change Matrix.trace ((χ (coneRotation i ^ n) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = _
  rw [Matrix.trace_smul, smul_eq_mul, map_pow, Complex.ofReal_pow]
  have hc : ((χ (coneRotation i) : ℝ) : ℂ) =
      ![↑(χ (coneRotation 0)), 1, ↑(χ (coneRotation 0))] i := by
    fin_cases i
    · rfl
    · have h := cone_values χ hχ 1
      change χ (coneRotation 1) = 1 at h
      change (χ (coneRotation 1) : ℂ) = 1
      rw [h, Complex.ofReal_one]
    · have h := cone_values χ hχ 2
      change χ (coneRotation 2) = χ (coneRotation 0) at h
      change (χ (coneRotation 2) : ℂ) = (χ (coneRotation 0) : ℂ)
      rw [h]
  rw [hc, mul_comm]
  norm_num

set_option pp.fullNames true in
#print axioms cone_values
set_option pp.fullNames true in
#print axioms trivial_of_cone_value
set_option pp.fullNames true in
#print axioms trace_cone

end Bolza.SpectralTrace.LineScalarTwist
