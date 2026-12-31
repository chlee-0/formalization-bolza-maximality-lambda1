/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialRows
import Bolza.PaperSkeleton.IntegratedChart.LengthSliceTrapezoid
import Batteries.Tactic.OpenPrivate

/-! The reference seam polynomial constants. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Seam

open LengthMap
open TrialRows (Plane)
open LengthMap.Program (ref)
open Real
open scoped BigOperators
open private seamFactor from Bolza.PaperSkeleton.IntegratedChart.TrialRows

def wω : ℝ := Program.w ref 0
def ry : ℝ := Program.y₀ ref
def rs : ℝ := Program.sig ref

theorem w_sq : wω * wω = 1 + √2 / 2 := by
  have hw := bolza.prog_w 0
  rw [HalfLengths.bolza_x 0, bolza_len] at hw
  unfold wω
  nlinarith only [hw]
theorem w_pos : 0 < wω := bolza.w_pos 0
theorem x0_ref : Program.x₀ ref = 0 := by
  change (Program.w ref 0 ^ 2 - Program.w ref 0 ^ 2) / Program.w ref 0 = 0; rw [sub_self, zero_div]
theorem d0_ref : Program.d₀ ref = √3 * wω := by
  rw [Program.d₀, x0_ref]; change √(4 * wω ^ 2 - (0 + wω) ^ 2) = _
  rw [show 4 * wω ^ 2 - (0 + wω) ^ 2 = 3 * wω ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq w_pos.le]
theorem y_eq : ry = wω * (1 / √3) := by
  rw [ry, Program.y₀, d0_ref]; change (wω ^ 2 + wω ^ 2 - wω ^ 2) / (√3 * wω) = _
  have := w_pos; have : 0 < √3 := by positivity
  field_simp; ring
theorem d0_y : Program.d₀ ref = 3 * ry := by
  rw [d0_ref, y_eq]; have s := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); have : 0 < √3 := by positivity
  field_simp; linear_combination wω * s
theorem R2_eq : Program.R2 ref = (4 + √2 * 2) / 3 := by
  change wω ^ 2 + ry ^ 2 = _; rw [y_eq]
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num); have q := w_sq
  rw [mul_pow, one_div, inv_pow, s]; linear_combination (4 / 3 : ℝ) * q
theorem sg_eq : rs = √((1 + √2 * 2) / 3) := by rw [rs, Program.sig, R2_eq]; congr 1; ring

/-- the vectors `n_i` -/
def nv : Fin 3 → Plane := ![(-wω, -ry), (wω, -ry), (0, 2 * ry)]
theorem n_eq (i : Fin 3) : Program.n ref i = nv i := by
  fin_cases i
  · rfl
  · rfl
  · change (Program.x₀ ref, Program.d₀ ref - Program.y₀ ref) = (0, 2 * ry); rw [x0_ref, d0_y, show Program.y₀ ref = ry from rfl]; congr 1; ring

theorem seam_eq (q : Plane) : seamFactor q = (wω * q.1 + ry * q.2 + rs) * (ry * q.2 - wω * q.1 + rs) * (((-2 : ℤ) : ℝ) * (ry * q.2) + rs) := by
  unfold seamFactor
  rw [Fin.prod_univ_three, n_eq, n_eq, n_eq]
  simp only [nv, Bolza.PaperSkeleton.IntegratedChart.LengthMap.dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show Program.sig ref = rs from rfl]; push_cast; ring

theorem w_ry : wω ^ 2 = 3 * ry ^ 2 := by
  rw [y_eq, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; ring

theorem rs_le : 0 ≤ rs ∧ rs ≤ 1.1297 := by
  have s : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [sg_eq]; exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩⟩
theorem ry_le : 0 ≤ ry ∧ ry ≤ 0.7544 := by
  have s : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e := w_ry; have w := w_sq
  have p : 0 ≤ ry := by rw [y_eq]; have := w_pos; positivity
  exact ⟨p, (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2⟩

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Seam
