/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Bolza.KYBall.KYNativeZDerivativeRows

/-! The formulas in `KYNativeZDerivativeRows` compute derivatives of the trial functions.
`polynomialS`, `polynomialW`: partial derivatives of `polynomialC`. `trialDeriv`: coframe derivative of `r ^ (3/2) * P`.
`Column.square`, `squares`, `value`, `values`: coframe derivatives `(1 - z * w) * d/dz` and `(1 - z * w) * d/dw` of the three columns.
`Column.gradient`: product of `value` and `values`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeRows

open Complex
open scoped BigOperators
open OctagonResidualTrial (coefficients)
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassComplexTrial (radial klein angle polynomialC squareTrial)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

theorem tableC_hasDerivAt {S W : ℂ → ℂ} {S' W' x : ℂ} (hS : HasDerivAt S S' x) (hW : HasDerivAt W W' x) :
    HasDerivAt (fun x => tableC (S x) (W x)) (tableS (S x) (W x) * S' + tableW (S x) (W x) * W') x := by
  have h := HasDerivAt.fun_sum (u := Finset.range 7) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.range (27 - 4 * j)) fun i _ =>
      (((hS.sub_const (3 / 5)).fun_pow i).const_mul
        (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ)).fun_mul (hW.fun_pow j)
  refine h.congr_deriv ?_
  simp only [tableS, tableW, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `polynomialS` and `polynomialW` are the partial derivatives of `polynomialC`. -/
theorem polynomialC_hasDerivAt {S W : ℂ → ℂ} {S' W' x : ℂ} (hS : HasDerivAt S S' x) (hW : HasDerivAt W W' x) :
    HasDerivAt (fun x => polynomialC (S x) (W x))
      (polynomialS (S x) (W x) * S' + polynomialW (S x) (W x) * W') x := by
  have hF := ((((hS.const_sub 1).fun_mul ((hS.const_sub 2).fun_pow 2)).fun_add hW).div_const 4000000000).fun_mul
    (tableC_hasDerivAt hS hW)
  refine hF.congr_deriv ?_
  simp only [polynomialS, polynomialW]
  norm_num
  ring

theorem radial_hasDerivAt {x y : ℂ} (h : 1 + x * y ≠ 0) :
    HasDerivAt (fun x => radial x y) (-2 * y / (1 + x * y) ^ 2) x := by
  have hm : HasDerivAt (fun x : ℂ => x * y) y x := by simpa using (hasDerivAt_id x).mul_const y
  refine ((hm.const_sub 1).fun_div (hm.const_add 1) h).congr_deriv ?_
  congr 1; ring

theorem angle_hasDerivAt {x y : ℂ} (h : 1 + x * y ≠ 0) :
    HasDerivAt (fun x => angle x y)
      (4 * (klein x y ^ 3 - klein y x ^ 3 * y ^ 2) / (1 + x * y) ^ 2) x := by
  have hm : HasDerivAt (fun x : ℂ => x * y) y x := by simpa using (hasDerivAt_id x).mul_const y
  have hm' : HasDerivAt (fun x : ℂ => y * x) y x := by simpa using (hasDerivAt_id x).const_mul y
  have h' : 1 + y * x ≠ 0 := by rwa [mul_comm]
  have h1 : HasDerivAt (fun x => klein x y) (2 / (1 + x * y) ^ 2) x :=
    (((hasDerivAt_id x).const_mul 2).fun_div (hm.const_add 1) h).congr_deriv (by
      simp only [id]; congr 1; ring)
  have h2 : HasDerivAt (fun x => klein y x) (-(2 * y ^ 2) / (1 + x * y) ^ 2) x :=
    ((hasDerivAt_const x (2 * y)).fun_div (hm'.const_add 1) h').congr_deriv (by
      rw [mul_comm y x]; congr 1; ring)
  refine (((h1.fun_pow 4).fun_add (h2.fun_pow 4)).div_const 2).congr_deriv ?_
  norm_num
  ring

/-- The derivative of the factor `P` along the first argument. -/
theorem trialPoly_hasDerivAt {x y : ℂ} (h : 1 + x * y ≠ 0) :
    HasDerivAt (fun x => trialPoly x y)
      (polynomialS (sideC x y) (angle x y ^ 2 / 4) *
          ((Real.sqrt 2 : ℂ) * (-(2 * radial x y * (-2 * y / (1 + x * y) ^ 2)))) +
        polynomialW (sideC x y) (angle x y ^ 2 / 4) *
          (2 * angle x y * (4 * (klein x y ^ 3 - klein y x ^ 3 * y ^ 2) / (1 + x * y) ^ 2) / 4)) x := by
  have hs := (((radial_hasDerivAt h).fun_pow 2).const_sub 1).const_mul (Real.sqrt 2 : ℂ)
  have hw := ((angle_hasDerivAt h).fun_pow 2).div_const 4
  refine (polynomialC_hasDerivAt hs hw).congr_deriv ?_
  simp only [sideC]
  norm_num

/-- The algebra behind `trialDeriv`: `r * P'` and `3 r' P / 2`, multiplied by `1 - x * y`. -/
theorem trialDeriv_eq {x y D : ℂ} (h : 1 + x * y ≠ 0) (hD : HasDerivAt (fun x => trialPoly x y) D x) :
    (1 - x * y) * (3 / 2 * (-2 * y / (1 + x * y) ^ 2) * trialPoly x y + radial x y * D) =
      trialDeriv x y := by
  rw [hD.unique (trialPoly_hasDerivAt h)]
  have hr : 1 + radial x y = 2 / (1 + x * y) := by simp only [radial]; field_simp; ring
  simp only [trialDeriv, hr]
  generalize polynomialS (sideC x y) (angle x y ^ 2 / 4) = Ps
  generalize polynomialW (sideC x y) (angle x y ^ 2 / 4) = Pw
  generalize trialPoly x y = P
  generalize (Real.sqrt 2 : ℂ) = s
  simp only [angle, radial, klein, mul_comm y x]
  field_simp
  ring

/-- The coframe derivative of `squareTrial` in its first argument. -/
theorem squareTrial_hasDerivAt {x y : ℂ} (h : 1 + x * y ≠ 0) :
    ∃ D, HasDerivAt (fun x => squareTrial x y) D x ∧
      (1 - x * y) * D = 2 * radial x y ^ 2 * trialPoly x y * trialDeriv x y := by
  have hP := trialPoly_hasDerivAt h
  refine ⟨_, ((radial_hasDerivAt h).fun_pow 3).fun_mul (hP.fun_pow 2), ?_⟩
  rw [← trialDeriv_eq h hP]
  change (1 - x * y) * (_ * trialPoly x y ^ 2 + _ * (_ * trialPoly x y ^ (2 - 1) * _)) = _
  norm_num
  ring

/-- The coframe derivative of `r ^ (3/2) * P`, for `radial x y` in the slit plane. -/
theorem column_hasDerivAt {x y : ℂ} (h : 1 + x * y ≠ 0) (hr : radial x y ∈ slitPlane) :
    ∃ D, HasDerivAt (fun x => root (radial x y) ^ 3 * trialPoly x y) D x ∧
      (1 - x * y) * D = root (radial x y) * trialDeriv x y := by
  have hP := trialPoly_hasDerivAt h
  have hR := (radial_hasDerivAt h).cpow_const (c := (2⁻¹ : ℂ)) hr
  refine ⟨_, (hR.fun_pow 3).fun_mul hP, ?_⟩
  rw [← trialDeriv_eq h hP]
  have h0 : radial x y ≠ 0 := slitPlane_ne_zero hr
  have hs : root (radial x y) ^ 2 = radial x y := cpow_nat_inv_pow _ two_ne_zero
  have hi : radial x y ^ ((2⁻¹ : ℂ) - 1) = root (radial x y) / radial x y := by
    rw [cpow_sub _ _ h0, cpow_one]; rfl
  rw [hi]
  change (1 - x * y) * (((3 : ℕ) : ℂ) * root (radial x y) ^ 2 * _ * _ + root (radial x y) ^ 3 * _) = _
  rw [show root (radial x y) ^ 3 = root (radial x y) * root (radial x y) ^ 2 by ring, hs]
  field_simp
  push_cast
  ring

theorem radial_swap (x y : ℂ) : radial y x = radial x y := by simp only [radial, mul_comm y x]

theorem angle_swap (x y : ℂ) : angle y x = angle x y := by simp only [angle, add_comm (klein y x ^ 4)]

theorem trialPoly_swap (x y : ℂ) : trialPoly y x = trialPoly x y := by
  simp only [trialPoly, sideC, radial_swap x y, angle_swap x y]

/-- `c` is the column at `(z, w)` of the pair of maps `T`, `U`: its phases are the coframe factors. -/
structure Frame (c : Column) (T U : ℂ → ℂ) (z w : ℂ) : Prop where
  x_eq : c.x = T z
  y_eq : c.y = U w
  left : ∃ D, HasDerivAt T D z ∧ (1 - z * w) * D = c.phase * (1 - T z * U w)
  right : ∃ D, HasDerivAt U D w ∧ (1 - z * w) * D = c.phases * (1 - T z * U w)

variable {c : Column} {T U : ℂ → ℂ} {z w : ℂ}

/-- `Column.square` is the coframe derivative of the column square in `z`. -/
theorem Frame.square (f : Frame c T U z w) (h : 1 + c.x * c.y ≠ 0) :
    ∃ D, HasDerivAt (fun z => squareTrial (T z) (U w)) D z ∧ (1 - z * w) * D = c.square := by
  obtain ⟨E, hT, hE⟩ := f.left
  rw [f.x_eq, f.y_eq] at h
  obtain ⟨D, hD, hG⟩ := squareTrial_hasDerivAt h
  refine ⟨D * E, hD.comp z hT, ?_⟩
  simp only [Column.square, Column.deriv, f.x_eq, f.y_eq]
  linear_combination D * hE + c.phase * hG

/-- `Column.squares` is the coframe derivative of the column square in `w`. -/
theorem Frame.squares (f : Frame c T U z w) (h : 1 + c.x * c.y ≠ 0) :
    ∃ D, HasDerivAt (fun w => squareTrial (T z) (U w)) D w ∧ (1 - z * w) * D = c.squares := by
  obtain ⟨E, hU, hE⟩ := f.right
  rw [f.x_eq, f.y_eq, mul_comm] at h
  obtain ⟨D, hD, hG⟩ := squareTrial_hasDerivAt h
  have hs : (fun x => squareTrial x (T z)) = fun x => squareTrial (T z) x := by
    funext x
    simp only [squareTrial, radial_swap (T z) x, angle_swap (T z) x]
  rw [hs] at hD
  refine ⟨D * E, hD.comp w hU, ?_⟩
  rw [radial_swap (T z), trialPoly_swap (T z)] at hG
  simp only [Column.squares, Column.derivs, f.x_eq, f.y_eq]
  linear_combination D * hE + c.phases * hG

/-- `Column.value` is the coframe derivative of the column in `z`. -/
theorem Frame.value (f : Frame c T U z w) (h : 1 + c.x * c.y ≠ 0) (hr : radial c.x c.y ∈ slitPlane) :
    ∃ D, HasDerivAt (fun z => root (radial (T z) (U w)) ^ 3 * trialPoly (T z) (U w)) D z ∧
      (1 - z * w) * D = c.value := by
  obtain ⟨E, hT, hE⟩ := f.left
  rw [f.x_eq, f.y_eq] at h hr
  obtain ⟨D, hD, hG⟩ := column_hasDerivAt h hr
  refine ⟨D * E, hD.comp z hT, ?_⟩
  simp only [Column.value, Column.deriv, f.x_eq, f.y_eq]
  linear_combination D * hE + c.phase * hG

/-- `Column.values` is the coframe derivative of the column in `w`. -/
theorem Frame.values (f : Frame c T U z w) (h : 1 + c.x * c.y ≠ 0) (hr : radial c.x c.y ∈ slitPlane) :
    ∃ D, HasDerivAt (fun w => root (radial (T z) (U w)) ^ 3 * trialPoly (T z) (U w)) D w ∧
      (1 - z * w) * D = c.values := by
  obtain ⟨E, hU, hE⟩ := f.right
  rw [f.x_eq, f.y_eq] at h hr
  rw [mul_comm] at h
  rw [← radial_swap] at hr
  obtain ⟨D, hD, hG⟩ := column_hasDerivAt h hr
  have hs : (fun x => root (radial x (T z)) ^ 3 * trialPoly x (T z)) =
      fun x => root (radial (T z) x) ^ 3 * trialPoly (T z) x := by
    funext x
    rw [radial_swap (T z) x, trialPoly_swap (T z) x]
  rw [hs] at hD
  refine ⟨D * E, hD.comp w hU, ?_⟩
  rw [radial_swap (T z)] at hG
  simp only [Column.values, Column.derivs, f.x_eq, f.y_eq]
  linear_combination D * hE + c.phases * hG

theorem translate_coframe {x y : ℂ} (hx : 1 - shiftV * x ≠ 0) (hy : 1 - shiftV * y ≠ 0) :
    ∃ D, HasDerivAt translate D x ∧
      (1 - x * y) * D = translatePhase x y * (1 - (translate x : ℂ) * (translate y : ℂ)) := by
  have h := ((hasDerivAt_id x).sub_const shiftV).fun_div
    (((hasDerivAt_id x).const_mul shiftV).const_sub 1) hx
  refine ⟨_, h, ?_⟩
  change _ = (1 - shiftV * y) / (1 - shiftV * x) *
    (1 - (x - shiftV) / (1 - shiftV * x) * ((y - shiftV) / (1 - shiftV * y)))
  have ha := mul_inv_cancel₀ hx
  have hb := mul_inv_cancel₀ hy
  simp only [id, div_eq_mul_inv, ← inv_pow]
  linear_combination (1 - shiftV * y) * (1 - shiftV * x)⁻¹ * ha +
    (x - shiftV) * (y - shiftV) * (1 - shiftV * x)⁻¹ ^ 2 * hb

theorem turn_mul (z w : ℂ) : turn z * turnPartner w = z * w := by
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  simp only [turn, turnPartner]
  linear_combination (1 - I ^ 2) * z * w * h2 - z * w / 2 * I_sq

theorem frameX (hz : 1 - shiftV * z ≠ 0) (hw : 1 - shiftV * w ≠ 0) :
    Frame (columnX z w) translate translate z w := by
  refine ⟨rfl, rfl, translate_coframe hz hw, ?_⟩
  obtain ⟨D, hD, h⟩ := translate_coframe hw hz
  exact ⟨D, hD, by simp only [columnX]; linear_combination h⟩

theorem frameY (hz : 1 - shiftV * turn z ≠ 0) (hw : 1 - shiftV * turnPartner w ≠ 0) :
    Frame (columnY z w) (fun z => translate (turn z)) (fun w => translate (turnPartner w)) z w := by
  have ht : HasDerivAt turn (turn 1) z := by
    refine ((hasDerivAt_id z).const_mul (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I))).congr_deriv ?_
    simp only [turn]
  have hp : HasDerivAt turnPartner (turnPartner 1) w := by
    refine ((hasDerivAt_id w).const_mul (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I))).congr_deriv ?_
    simp only [turnPartner]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · obtain ⟨D, hD, h⟩ := translate_coframe hz hw
    rw [turn_mul] at h
    exact ⟨D * turn 1, hD.comp z ht, by simp only [columnY]; linear_combination turn 1 * h⟩
  · obtain ⟨D, hD, h⟩ := translate_coframe hw hz
    rw [mul_comm (turnPartner w), turn_mul] at h
    exact ⟨D * turnPartner 1, hD.comp w hp, by
      simp only [columnY]; linear_combination turnPartner 1 * h⟩

theorem frameZ : Frame (columnZ z w) id id z w :=
  ⟨rfl, rfl, ⟨1, hasDerivAt_id z, by simp only [columnZ, id]; ring⟩,
    ⟨1, hasDerivAt_id w, by simp only [columnZ, id]; ring⟩⟩

/-- `Column.gradient` is the product of the two coframe derivatives when the phases cancel. -/
theorem gradient_eq (h : c.phase * c.phases = 1) : c.gradient = c.value * c.values := by
  have hs : root (radial c.x c.y) ^ 2 = radial c.x c.y := cpow_nat_inv_pow _ two_ne_zero
  simp only [Column.gradient, Column.value, Column.values, Column.deriv, Column.derivs]
  linear_combination -(trialDeriv c.x c.y * trialDeriv c.y c.x) *
    (hs + root (radial c.x c.y) ^ 2 * h)

theorem translatePhase_mul {x y : ℂ} (hx : 1 - shiftV * x ≠ 0) (hy : 1 - shiftV * y ≠ 0) :
    translatePhase x y * translatePhase y x = 1 := by
  rw [translatePhase, translatePhase, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hx hy)]

theorem phaseX (hz : 1 - shiftV * z ≠ 0) (hw : 1 - shiftV * w ≠ 0) :
    (columnX z w).phase * (columnX z w).phases = 1 := translatePhase_mul hz hw

theorem phaseY (hz : 1 - shiftV * turn z ≠ 0) (hw : 1 - shiftV * turnPartner w ≠ 0) :
    (columnY z w).phase * (columnY z w).phases = 1 := by
  simp only [columnY]
  linear_combination turn 1 * turnPartner 1 * translatePhase_mul hz hw + turn_mul 1 1

theorem phaseZ : (columnZ z w).phase * (columnZ z w).phases = 1 := one_mul 1

end Bolza.KYBall.KYNativeZDerivativeRows
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.polynomialC_hasDerivAt
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.trialDeriv_eq
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.squareTrial_hasDerivAt
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.column_hasDerivAt
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Frame.square
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Frame.squares
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Frame.value
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.Frame.values
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.frameX
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.frameY
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.frameZ
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.gradient_eq
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.phaseX
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.phaseY
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.phaseZ
