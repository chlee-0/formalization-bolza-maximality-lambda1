/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalGeometry
import Bolza.R2AOctagonGenerators.MatrixRelations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalProjectiveTrace

open scoped UpperHalfPlane MatrixGroups
open R2AOctagonGenerators.MatrixRelations (project)
open EllipticOrbitalGeometry

theorem alpha_eq_of_project_eq {A B : SL(2, ℝ)} (h : project A = project B) :
    alpha A = alpha B := by
  obtain ⟨C, hC, rfl⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center (SL(2, ℝ)))).mp h
  obtain ⟨r, hr, hm⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hC
  have hs : r ^ 2 = 1 := by simpa using hr
  have ht : trace (A * C) = r * trace A := by
    unfold trace
    rw [Matrix.SpecialLinearGroup.coe_mul, ← hm, Matrix.scalar_apply,
      ← Matrix.smul_eq_mul_diagonal, Matrix.trace_smul, smul_eq_mul]
  simp only [alpha, ht, mul_pow, hs, one_mul]

private theorem project_eq_one_of_entry_zero {A : SL(2, ℝ)} {p : ℍ}
    (hf : A • p = p) (h : A 1 0 = 0) : project A = 1 := by
  obtain ⟨hd, hb⟩ := fixed_entries hf
  simp only [h, mul_zero, zero_mul, neg_zero, sub_eq_zero] at hd hb
  have hdet := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero, ← hd, ← pow_two] at hdet
  have hm : Matrix.scalar (Fin 2) (A 0 0) = (A : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, ← hd, hb, h]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨A 0 0, by simpa using hdet, hm⟩

theorem alpha_lt_one_of_fixed_lift {A : SL(2, ℝ)} {p : ℍ}
    (hne : project A ≠ 1) (hf : A • p = p) : alpha A < 1 := by
  have hc : A 1 0 ≠ 0 := fun h => hne (project_eq_one_of_entry_zero hf h)
  have hpos : 0 < scale A := by
    rw [scale_eq hf]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc)) (sq_pos_of_pos p.im_pos)
  unfold scale at hpos
  linarith

end Bolza.SpectralTrace.EllipticOrbitalProjectiveTrace
