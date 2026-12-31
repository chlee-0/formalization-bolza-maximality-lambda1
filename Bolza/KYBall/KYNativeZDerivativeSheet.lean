/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeBounds
import Bolza.KYBall.KYNativeZFrontierCellColumns
import Bolza.KYBall.KYNativeZMassAnalytic
import Bolza.KYBall.KYNativeZRadialHalfPlane
import Bolza.KYBall.KYNativeZSlicePolynomialBound
import Bolza.KYBall.KYNativeZSliceRadiusReadout
import Bolza.KYBall.KYNativeZSliceSheetSound

/-! From `checks … = true` and the column caps at one point to the budgets of the four derivative rows.
`column_data`, `sheet_data`: the comparisons of the sheet as propositions.
`Point`: the caps of the three columns with the merged limits. `point_of_columns`: from `CellColumns` and the phase ratios.
`Point.reflect`: the same caps at the conjugate pair, for the lower arcs.
`rows_of_point`: SG, RU2, Q1 and alpha are at most `M 4`, `M 7`, `M 8` and `M 3`.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeSheet

open Complex
open scoped ComplexConjugate
open KYNativeZMassComplexTrial (radial klein angle polynomialC)
open KYNativeZSlicePolynomialIdentity (eval)
open KYNativeZMassComplex (turnPartner turn_partner translate_conj)
open KYNativeZMassAnalytic (shift)
open KYNativeZMassAxisFormula (denominator one_add_product radial_translated klein_translated)
open KYNativeZFrontierJetCheck (Limits AxisLimits qPlus qMinus tLower tUpper)
open KYNativeZFrontierCellColumns (CellColumns translated)
open KYNativeZSliceArithmetic (ColumnCaps Column Sheet recentered merge checks products coefficientSum tableXY tableZ
  qBudget tBudget rightQ leftQ leftT rightT rightQ_checks leftQ_checks leftT_checks rightT_checks)
open KYNativeZSliceSheetSound (TrialData trial_data row_budget)
open KYNativeZDerivativeRows
open KYNativeZDerivativeBounds (Caps Bound bound_of_caps field_le rows_le re_ge shift_le_of_re shift_le_of_product)
open private columnComparisons from Bolza.KYBall.KYNativeZSliceArithmetic
open private translate turn from Bolza.KYBall.KYNativeZMassSum
open private v from Bolza.KYBall.KYNativeZFrontierCellColumns
open private axisParameter factor_denominator turn_product from Bolza.KYBall.KYNativeZMassAnalytic

/-! ### The comparisons of the sheet -/

/-- The five comparisons of a column that `TrialData` does not contain. -/
structure DerivData (T : Array (Array ℚ)) (L : ColumnCaps) (C : KYNativeZSliceArithmetic.Column) : Prop where
  radialDeriv : coefficientSum T L.radial (L.quartic ^ 2 / 4) true false ≤ C.radialDeriv
  angularDeriv : coefficientSum T L.radial (L.quartic ^ 2 / 4) false true ≤ C.angularDeriv
  radial : C.radialSq ≤ C.radial ^ 2
  motion : C.radial * (2 * L.pair ^ 3 * (1 + C.radial) + L.pair ^ 5 * C.inverseShift) ≤ C.angleMotion
  trialDeriv : L.phase * C.radialPower * (2 * 1.4142136 * C.radialSq * L.pair * C.radialDeriv +
    L.quartic * C.angleMotion * C.angularDeriv / 2 + (3 / 2) * L.pair * C.value) ≤ C.trialDeriv

private theorem column_data {T : Array (Array ℚ)} {a b : ℚ} {L : ColumnCaps} {C : KYNativeZSliceArithmetic.Column}
    (h : (columnComparisons T a b L C).all id = true) : DerivData T L C := by
  simp only [columnComparisons, List.all_cons, List.all_nil, id_eq, Bool.and_eq_true,
    decide_eq_true_eq, and_true] at h
  obtain ⟨_, hS, hW, _, hR, _, hM, _, hD⟩ := h
  exact ⟨hS, hW, hR, hM, hD⟩

/-- The comparisons of the sheet outside the columns, without the budgets. -/
structure FieldData (H : KYNativeZSliceArithmetic.Merged) (S : Sheet) : Prop where
  real_pos : 0 < S.realRadial
  real : 17 / 20 + H.xy.radial ≤ (1 - S.realRadial ^ 2) * 1.4142135
  shiftXY : 2 ≤ S.xy.inverseShift * (1 + S.realRadial)
  shiftZ : S.z.inverseShift = 1 + H.product
  branch : H.argument ≤ S.field.branch ^ 4
  scalar : (1 + H.product) ^ 2 * (1 + H.argument / (28 * (1 - H.argument))) ^ 4 ≤ S.field.scalar
  xy : S.field.scalar * (1 + S.field.branch ^ 2) ≤ S.field.xy
  z : 2 * S.field.scalar * S.field.branch ≤ S.field.z
  guard : H.shift + H.product < 1

theorem sheet_data {X Z : Array (Array ℚ)} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (h : (checks X Z L S M).all id = true) :
    DerivData X (merge L).xy S.xy ∧ DerivData Z (merge L).z S.z ∧ FieldData (merge L) S := by
  simp only [checks, List.all_append, Bool.and_eq_true] at h
  refine ⟨column_data h.1.1.1, column_data h.1.1.2, ?_⟩
  have h' := h.1.2
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_eq_true, decide_eq_true_eq, and_true, and_assoc] at h'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h'
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

/-! ### The caps at one point -/

/-- The caps of one column in the merged limits. They are symmetric under the exchange of the partners. -/
structure ColumnPoint (L : ColumnCaps) (centre : ℚ) (c : KYNativeZDerivativeRows.Column) : Prop where
  denominator : 1 + c.x * c.y ≠ 0
  radial : ‖(Real.sqrt 2 : ℂ) * (1 - radial c.x c.y ^ 2) - (centre : ℂ)‖ ≤ (L.radial : ℝ)
  quartic : (‖klein c.x c.y‖ ^ 4 + ‖klein c.y c.x‖ ^ 4) / 2 ≤ (L.quartic : ℝ)
  first : ‖klein c.x c.y‖ ≤ (L.pair : ℝ)
  partner : ‖klein c.y c.x‖ ≤ (L.pair : ℝ)
  phase : ‖c.phase‖ ≤ (L.phase : ℝ)
  phases : ‖c.phases‖ ≤ (L.phase : ℝ)
  phase_mul : c.phase * c.phases = 1

/-- The caps of the three columns at `(z, w)`. -/
structure Point (L : Limits) (z w : ℂ) : Prop where
  X : ColumnPoint (merge L).xy (17 / 20) (columnX z w)
  Y : ColumnPoint (merge L).xy (17 / 20) (columnY z w)
  Z : ColumnPoint (merge L).z (2 / 5) (columnZ z w)
  reX : 0 < (radial (columnX z w).x (columnX z w).y).re
  reY : 0 < (radial (columnY z w).x (columnY z w).y).re
  product : ‖z * w‖ ≤ ((merge L).product : ℝ)

/-- The caps of a column and the comparisons of the sheet give `Caps`. -/
private theorem caps_of_point {a b : ℚ} {L : ColumnCaps} {C : KYNativeZSliceArithmetic.Column}
    {c : KYNativeZDerivativeRows.Column} (hT : TrialData (recentered (a / b)) a b L C)
    (hD : DerivData (recentered (a / b)) L C) (hR : 0 ≤ C.radial) (hP : 0 ≤ C.radialPower)
    (hCentre : ((a / b : ℚ) : ℝ) ≤ Real.sqrt 2) (h : ColumnPoint L (a / b) c)
    (hS : ‖2 / (1 + radial c.x c.y)‖ ≤ (C.inverseShift : ℝ)) :
    Caps c.x c.y L.pair L.quartic C.value C.radialDeriv C.angularDeriv C.radialSq C.radial C.radialPower
      C.inverseShift C.angleMotion := by
  have hq : ‖angle c.x c.y‖ ≤ (L.quartic : ℝ) := by
    rw [angle, norm_div, norm_ofNat]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
    simpa only [norm_pow] using h.quartic
  have hw : ‖angle c.x c.y ^ 2 / 4‖ ≤ ((L.quartic ^ 2 / 4 : ℚ) : ℝ) := by
    rw [norm_div, norm_pow, norm_ofNat]
    push_cast
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq 2) (by norm_num)
  have hE (s w : ℂ) : eval (recentered (a / b)) (s - ((a / b : ℚ) : ℂ)) w = polynomialC s w :=
    KYNativeZSlicePolynomialIdentity.eval_recentered (a / b) s w
  refine ⟨h.denominator, h.first, h.partner, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS, ?_⟩
  · exact (KYNativeZSlicePolynomialBound.norm_polynomial_le (a / b) h.radial hw).trans
      (Rat.cast_le.2 hT.polynomial)
  · exact (KYNativeZDerivativeBounds.polynomialS_le hE h.radial hw).trans (Rat.cast_le.2 hD.radialDeriv)
  · exact (KYNativeZDerivativeBounds.polynomialW_le hE h.radial hw).trans (Rat.cast_le.2 hD.angularDeriv)
  · refine KYNativeZSliceRadiusReadout.radial_norm_sq_le hCentre ?_ ?_ (R := (L.radial : ℝ))
    · simpa only [ofReal_ratCast] using h.radial
    · simpa only [Rat.cast_sub] using hT.radial
  · exact_mod_cast hD.radial
  · exact_mod_cast hR
  · exact_mod_cast hT.power
  · exact_mod_cast hP
  · exact_mod_cast hD.motion

private theorem bound_of_point {a b : ℚ} {L : ColumnCaps} {C : KYNativeZSliceArithmetic.Column}
    {c : KYNativeZDerivativeRows.Column} (hT : TrialData (recentered (a / b)) a b L C)
    (hD : DerivData (recentered (a / b)) L C) (hR : 0 ≤ C.radial) (hP : 0 ≤ C.radialPower)
    (hCentre : ((a / b : ℚ) : ℝ) ≤ Real.sqrt 2) (h : ColumnPoint L (a / b) c)
    (hS : ‖2 / (1 + radial c.x c.y)‖ ≤ (C.inverseShift : ℝ)) :
    Bound c (C.trial : ℝ) (C.trialDeriv : ℝ) := by
  refine bound_of_caps (caps_of_point hT hD hR hP hCentre h hS) h.phase h.phases h.phase_mul ?_ ?_
  · exact_mod_cast hT.trial
  · have := (Rat.cast_le (K := ℝ)).2 hD.trialDeriv
    push_cast at this ⊢
    norm_num at this ⊢
    exact this

/-! ### The four rows -/

/-- The sign conditions that are not comparisons of the sheet. -/
structure Signs (S : Sheet) : Prop where
  radialXY : 0 ≤ S.xy.radial
  radialZ : 0 ≤ S.z.radial
  powerXY : 0 ≤ S.xy.radialPower
  powerZ : 0 ≤ S.z.radialPower
  branch : 0 ≤ S.field.branch

private theorem centre_le {c : ℚ} (h : c ≤ 1) : (c : ℝ) ≤ Real.sqrt 2 :=
  (by exact_mod_cast h : (c : ℝ) ≤ 1).trans (Real.le_sqrt_of_sq_le (by norm_num))

/-- `scalar` bounds the field factor `(1 - z w)^2 E^4` from the Euler estimate `‖E‖ ≤ 1 + r/(28 (1 - r))`. -/
theorem fieldFactor_le {X Z : Array (Array ℚ)} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (hChecks : (checks X Z L S M).all id = true) {p E : ℂ} (hp : ‖p‖ ≤ ((merge L).product : ℝ))
    (hE : ‖E‖ ≤ 1 + ((merge L).argument : ℝ) / (28 * (1 - ((merge L).argument : ℝ)))) :
    ‖(1 - p) ^ 2 * E ^ 4‖ ≤ (S.field.scalar : ℝ) := by
  have h1 : ‖1 - p‖ ≤ 1 + ((merge L).product : ℝ) :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hp])
  rw [norm_mul, norm_pow, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) hE 4)
    (by positivity) (sq_nonneg _)).trans ?_
  exact_mod_cast (sheet_data hChecks).2.2.scalar

theorem rows_of_point {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {J z w b bs f₀ fs : ℂ}
    (hChecks : (checks tableXY tableZ L S M).all id = true) (hS : Signs S) (h : Point L z w)
    (hJ : ‖J‖ ≤ ((merge L).density : ℝ))
    (hb : ‖b ^ 4‖ ≤ ((merge L).argument : ℝ)) (hbs : ‖bs ^ 4‖ ≤ ((merge L).argument : ℝ))
    (hf : ‖f₀‖ ≤ (S.field.scalar : ℝ)) (hfs : ‖fs‖ ≤ (S.field.scalar : ℝ)) :
    ‖sgC J z w b bs f₀ fs‖ ≤ (M 4 : ℝ) ∧ ‖ru2C J z w‖ ≤ (M 7 : ℝ) ∧
      ‖q1C J z w b bs f₀ fs‖ ≤ (M 8 : ℝ) ∧ ‖alphaC J z w b bs f₀ fs‖ ≤ (M 3 : ℝ) := by
  obtain ⟨tXY, tZ⟩ := trial_data hChecks
  obtain ⟨dXY, dZ, F⟩ := sheet_data hChecks
  have hv : (2 : ℝ) ≤ (S.xy.inverseShift : ℝ) * (1 + (S.realRadial : ℝ)) := by exact_mod_cast F.shiftXY
  have hl : (0 : ℝ) < (S.realRadial : ℝ) := by exact_mod_cast F.real_pos
  have hreal : ((17 / 20 : ℚ) : ℝ) + ((merge L).xy.radial : ℝ) ≤ (1 - (S.realRadial : ℝ) ^ 2) * Real.sqrt 2 := by
    have h1 : (((17 / 20 : ℚ) + (merge L).xy.radial : ℚ) : ℝ) ≤
        (((1 - S.realRadial ^ 2) * 1.4142135 : ℚ) : ℝ) := by exact_mod_cast F.real
    have h2 : (1.4142135 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : (0 : ℝ) ≤ ((merge L).xy.radial : ℝ) := (norm_nonneg _).trans h.X.radial
    have h4 : (((1 - S.realRadial ^ 2) * 1.4142135 : ℚ) : ℝ) = (1 - (S.realRadial : ℝ) ^ 2) * 1.4142135 := by
      push_cast; norm_num
    have h5 : (((17 / 20 : ℚ) + (merge L).xy.radial : ℚ) : ℝ) =
        ((17 / 20 : ℚ) : ℝ) + ((merge L).xy.radial : ℝ) := Rat.cast_add _ _
    have h6 : (0 : ℝ) < ((17 / 20 : ℚ) : ℝ) := by norm_num
    rw [h4, h5] at h1
    have h7 : 0 ≤ 1 - (S.realRadial : ℝ) ^ 2 := by
      by_contra hn
      nlinarith only [h1, h3, h6, not_le.mp hn]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h7)
  have sXY {c : KYNativeZDerivativeRows.Column} (hc : ColumnPoint (merge L).xy (17 / 20) c)
      (hr : 0 < (radial c.x c.y).re) : ‖2 / (1 + radial c.x c.y)‖ ≤ (S.xy.inverseShift : ℝ) :=
    shift_le_of_re hl (re_ge hr (by simpa only [ofReal_ratCast] using hc.radial) hreal) hv
  have sZ : ‖2 / (1 + radial z w)‖ ≤ (S.z.inverseShift : ℝ) := by
    have e : (S.z.inverseShift : ℝ) = 1 + ((merge L).product : ℝ) := by exact_mod_cast F.shiftZ
    rw [e]
    exact shift_le_of_product h.Z.denominator h.product
  have cXY : ((17 / 20 : ℚ) : ℝ) ≤ Real.sqrt 2 := centre_le (by norm_num)
  have cZ : ((2 / 5 : ℚ) : ℝ) ≤ Real.sqrt 2 := centre_le (by norm_num)
  have bX := bound_of_point tXY dXY hS.radialXY hS.powerXY cXY h.X (sXY h.X h.reX)
  have bY := bound_of_point tXY dXY hS.radialXY hS.powerXY cXY h.Y (sXY h.Y h.reY)
  have bZ := bound_of_point tZ dZ hS.radialZ hS.powerZ cZ h.Z sZ
  have hB : (0 : ℝ) ≤ (S.field.branch : ℝ) := by exact_mod_cast hS.branch
  have branch {x : ℂ} (hx : ‖x ^ 4‖ ≤ ((merge L).argument : ℝ)) : ‖x‖ ≤ (S.field.branch : ℝ) := by
    rw [norm_pow] at hx
    exact le_of_pow_le_pow_left₀ (by norm_num) hB (hx.trans (by exact_mod_cast F.branch))
  have hxy : (S.field.scalar : ℝ) * (1 + (S.field.branch : ℝ) ^ 2) ≤ (S.field.xy : ℝ) := by exact_mod_cast F.xy
  have hz : 2 * (S.field.scalar : ℝ) * (S.field.branch : ℝ) ≤ (S.field.z : ℝ) := by exact_mod_cast F.z
  obtain ⟨r₄, r₇, r₈, r₃⟩ := rows_le hJ bX bY bZ (field_le (branch hbs) hfs hxy hz).1
    (field_le (branch hb) hf hxy hz).2
  have m₄ := (Rat.cast_le (K := ℝ)).2 (row_budget hChecks 4)
  have m₇ := (Rat.cast_le (K := ℝ)).2 (row_budget hChecks 7)
  have m₈ := (Rat.cast_le (K := ℝ)).2 (row_budget hChecks 8)
  have m₃ := (Rat.cast_le (K := ℝ)).2 (row_budget hChecks 3)
  refine ⟨r₄.trans (le_trans (le_of_eq ?_) m₄), r₇.trans (le_trans (le_of_eq ?_) m₇),
    r₈.trans (le_trans (le_of_eq ?_) m₈), r₃.trans (le_trans (le_of_eq ?_) m₃)⟩
  all_goals simp [products]

/-! ### The point from the checked columns -/

/-- The phase ratios of the two translated columns. `axisOK_sound` supplies these ratios separately from `CellColumns`. -/
structure Ratios (L : Limits) (z w : ℂ) : Prop where
  x : ‖translatePhase z w‖ ≤ (L.xAxis.ratio : ℝ)
  xs : ‖translatePhase w z‖ ≤ (L.xAxis.ratio : ℝ)
  y : ‖translatePhase (turn z) (turnPartner w)‖ ≤ (L.yAxis.ratio : ℝ)
  ys : ‖translatePhase (turnPartner w) (turn z)‖ ≤ (L.yAxis.ratio : ℝ)

private theorem turn_norm : ‖turn 1‖ = 1 ∧ ‖turnPartner 1‖ = 1 := by
  have h1 : turnPartner 1 = conj (turn 1) := by simpa only [map_one] using turn_partner 1
  have h2 : ‖turnPartner 1‖ = ‖turn 1‖ := by rw [h1, norm_conj]
  have h3 : ‖turn 1‖ * ‖turnPartner 1‖ = 1 := by rw [← norm_mul, turn_product, mul_one, norm_one]
  rw [h2] at h3 ⊢
  have h4 : ‖turn 1‖ = 1 := by nlinarith only [h3, norm_nonneg (turn 1)]
  exact ⟨h4, h4⟩

/-- The caps of a translated column, with its denominator and the sign of the radial value. -/
private theorem translated_point {A : AxisLimits} {z w : ℂ} (h : translated A z w (z * w))
    (hG : ‖z * w‖ + (A.shift : ℝ) < 1) :
    let x := translate z
    let y := translate w
    1 + x * y ≠ 0 ∧ ‖(Real.sqrt 2 : ℂ) * (1 - radial x y ^ 2) - ((17 / 20 : ℚ) : ℂ)‖ ≤ (A.col.radial : ℝ) ∧
      (‖klein x y‖ ^ 4 + ‖klein y x‖ ^ 4) / 2 ≤ (A.col.quartic : ℝ) ∧ ‖klein x y‖ ≤ (A.col.first : ℝ) ∧
      ‖klein y x‖ ≤ (A.col.partner : ℝ) ∧ 0 < (radial x y).re ∧
      translatePhase z w * translatePhase w z = 1 := by
  intro x y
  let D := 1 + z * w - shift z w
  obtain ⟨hCol, hShift, hD, hz, hw⟩ := h
  change ‖shift z w‖ ≤ (A.shift : ℝ) at hShift
  change D ≠ 0 at hD
  have hS2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hχ : 0 < Real.sqrt 2 - 1 := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hv : 1 - v ^ 2 = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
    have e : v ^ 2 = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by rw [v, ← ofReal_pow, Real.sq_sqrt hχ.le]
    rw [e, ofReal_sub, ofReal_one]
    linear_combination -hS2
  have hF : denominator v z w = (Real.sqrt 2 : ℂ) * D := factor_denominator z w
  have hDen : denominator v z w ≠ 0 := by rw [hF]; exact mul_ne_zero hS hD
  have hSwap : denominator v w z = denominator v z w := by
    simp only [denominator, mul_comm w z, add_comm w z]
  have hRad : radial x y = ((Real.sqrt 2 - 1 : ℝ) : ℂ) * ((1 - z * w) / D) := by
    change radial (KYNativeZMassAxisFormula.translate v z) (KYNativeZMassAxisFormula.translate v w) = _
    rw [radial_translated hz hw hDen, hF, hv]
    field_simp
  have hK : klein x y = (z - v) * (1 - v * w) * ((Real.sqrt 2 : ℂ) / D) := by
    change klein (KYNativeZMassAxisFormula.translate v z) (KYNativeZMassAxisFormula.translate v w) = _
    rw [klein_translated hz hw hDen, hF, ← hS2]
    field_simp
  have hKs : klein y x = (w - v) * (1 - v * z) * ((Real.sqrt 2 : ℂ) / D) := by
    change klein (KYNativeZMassAxisFormula.translate v w) (KYNativeZMassAxisFormula.translate v z) = _
    rw [klein_translated hw hz (hSwap.symm ▸ hDen), hSwap, hF, ← hS2]
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 + KYNativeZMassAxisFormula.translate v z * KYNativeZMassAxisFormula.translate v w ≠ 0
    rw [one_add_product hz hw]
    exact div_ne_zero hDen (mul_ne_zero hz hw)
  · rw [hRad]
    simpa only [D, shift, show axisParameter = v from rfl, ofReal_div, ofReal_ofNat, Rat.cast_div,
      Rat.cast_ofNat] using hCol.radial
  · rw [hK, hKs]; exact hCol.quartic
  · rw [hK]; exact hCol.first
  · rw [hKs]; exact hCol.partner
  · rw [hRad, ← mul_div_assoc]
    exact KYNativeZRadialHalfPlane.radial_re_pos hχ (by linarith only [hG, hShift])
  · change (1 - v * w) / (1 - v * z) * ((1 - v * z) / (1 - v * w)) = 1
    field_simp

/-- The checked columns, the phase ratios and the product cap give the point. -/
theorem point_of_columns {X Z : Array (Array ℚ)} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {z w : ℂ}
    (hChecks : (checks X Z L S M).all id = true) (h : CellColumns L z w) (hR : Ratios L z w)
    (hP : ‖z * w‖ ≤ (L.product : ℝ)) : Point L z w := by
  have hG : ((merge L).shift : ℝ) + (L.product : ℝ) < 1 := by exact_mod_cast (sheet_data hChecks).2.2.guard
  have hsX : (L.xAxis.shift : ℝ) ≤ ((merge L).shift : ℝ) := by exact_mod_cast le_max_left _ _
  have hsY : (L.yAxis.shift : ℝ) ≤ ((merge L).shift : ℝ) := by exact_mod_cast le_max_right _ _
  have hTurn : translated L.yAxis (turn z) (turnPartner w) (turn z * turnPartner w) := by
    rw [turn_product]; exact h.yAxis
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := translated_point h.xAxis (by linarith only [hG, hsX, hP])
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇⟩ :=
    translated_point hTurn (by rw [turn_product]; linarith only [hG, hsY, hP])
  have m {a b c : ℚ} {r : ℝ} (h : r ≤ (a : ℝ)) (hab : a ≤ b) (hbc : b ≤ c) : r ≤ (c : ℝ) :=
    h.trans (by exact_mod_cast hab.trans hbc)
  obtain ⟨t₁, t₂⟩ := turn_norm
  refine ⟨⟨x₁, m x₂ (le_max_left _ _) le_rfl, m x₃ (le_max_left _ _) le_rfl,
      m x₄ (le_max_left _ _) (le_max_left _ _), m x₅ (le_max_right _ _) (le_max_left _ _),
      m hR.x (le_max_left _ _) le_rfl, m hR.xs (le_max_left _ _) le_rfl, x₇⟩,
    ⟨y₁, m y₂ (le_max_right _ _) le_rfl, m y₃ (le_max_right _ _) le_rfl,
      m y₄ (le_max_left _ _) (le_max_right _ _), m y₅ (le_max_right _ _) (le_max_right _ _), ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, x₆, y₆, hP⟩
  · change ‖turn 1 * translatePhase (turn z) (turnPartner w)‖ ≤ _
    rw [norm_mul, t₁, one_mul]
    exact m hR.y (le_max_right _ _) le_rfl
  · change ‖turnPartner 1 * translatePhase (turnPartner w) (turn z)‖ ≤ _
    rw [norm_mul, t₂, one_mul]
    exact m hR.ys (le_max_right _ _) le_rfl
  · change turn 1 * translatePhase (turn z) (turnPartner w) *
      (turnPartner 1 * translatePhase (turnPartner w) (turn z)) = 1
    have t : turn 1 * turnPartner 1 = 1 := by rw [turn_product, mul_one]
    linear_combination (translatePhase (turn z) (turnPartner w) * translatePhase (turnPartner w) (turn z)) * t + y₇
  · change 1 + z * w ≠ 0
    intro h0
    have e : z * w = -1 := by linear_combination h0
    rw [e, norm_neg, norm_one] at hP
    have h1 : (0 : ℝ) ≤ (L.xAxis.shift : ℝ) := (norm_nonneg _).trans h.xAxis.2.1
    linarith only [hP, hG, hsX, h1]
  · simpa only [merge, columnZ, radial, ofReal_div, ofReal_ofNat, Rat.cast_div, Rat.cast_ofNat] using h.zAxis.radial
  · simpa only [merge, columnZ, klein, mul_comm w z] using h.zAxis.quartic
  · exact m h.zAxis.first (le_max_left _ _) le_rfl
  · have := m h.zAxis.partner (le_max_right L.zAxis.first _) le_rfl
    simpa only [merge, columnZ, klein, mul_comm w z] using this
  · simp [columnZ, merge]
  · simp [columnZ, merge]
  · simp [columnZ]

/-! ### Reflection -/

private theorem columnPoint_reflect {L : ColumnCaps} {m : ℚ} {x y p ps : ℂ} (h : ColumnPoint L m ⟨x, y, p, ps⟩) :
    ColumnPoint L m ⟨conj y, conj x, conj ps, conj p⟩ := by
  have hr : radial (conj y) (conj x) = conj (radial x y) := by
    simp only [radial, map_div₀, map_sub, map_add, map_mul, map_one, mul_comm (conj y)]
  have hk (a b : ℂ) : klein (conj a) (conj b) = conj (klein a b) := by
    simp only [klein, map_div₀, map_add, map_mul, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h.denominator
    have := congrArg conj h0
    simpa only [map_add, map_mul, map_one, conj_conj, map_zero, mul_comm y x] using this
  · have e : (Real.sqrt 2 : ℂ) * (1 - radial (conj y) (conj x) ^ 2) - (m : ℂ) =
        conj ((Real.sqrt 2 : ℂ) * (1 - radial x y ^ 2) - (m : ℂ)) := by
      rw [hr]; simp only [map_sub, map_mul, map_pow, map_one, conj_ofReal, map_ratCast]
    exact (((congrArg norm e).trans (norm_conj _)).le).trans h.radial
  · have := h.quartic
    simp only [hk, norm_conj] at this ⊢
    linarith only [this]
  · simpa only [hk, norm_conj] using h.partner
  · simpa only [hk, norm_conj] using h.first
  · simpa only [norm_conj] using h.phases
  · simpa only [norm_conj] using h.phase
  · change conj ps * conj p = 1
    rw [← map_mul, mul_comm ps p, show p * ps = 1 from h.phase_mul, map_one]

/-- The caps hold at the conjugate pair. With the conjugation of `diskC` this is the lower arc. -/
theorem Point.reflect {L : Limits} {z w : ℂ} (h : Point L z w) : Point L (conj w) (conj z) := by
  have hs (a b : ℂ) : translatePhase (conj a) (conj b) = conj (translatePhase a b) := by
    simp only [translatePhase, shiftV, map_div₀, map_sub, map_one, map_mul, conj_ofReal]
  have ht (a : ℂ) : turn (conj a) = conj (turnPartner a) := by
    have := congrArg conj (turn_partner (conj a))
    simpa only [conj_conj] using this.symm
  have h1 : turn 1 = conj (turnPartner 1) := by simpa only [map_one] using ht 1
  have h1' : turnPartner 1 = conj (turn 1) := by simpa only [map_one] using turn_partner 1
  have eX : columnX (conj w) (conj z) = ⟨conj (translate w), conj (translate z),
      conj (translatePhase w z), conj (translatePhase z w)⟩ := by
    simp only [columnX, translate_conj, hs]
  have eY : columnY (conj w) (conj z) = ⟨conj (translate (turnPartner w)), conj (translate (turn z)),
      conj (turnPartner 1 * translatePhase (turnPartner w) (turn z)),
      conj (turn 1 * translatePhase (turn z) (turnPartner w))⟩ := by
    simp only [columnY, ht, turn_partner, translate_conj, hs, map_mul, ← h1, ← h1']
  have eZ : columnZ (conj w) (conj z) = ⟨conj w, conj z, conj 1, conj 1⟩ := by simp only [columnZ, map_one]
  have hre (x y : ℂ) : (radial (conj y) (conj x)).re = (radial x y).re := by
    have : radial (conj y) (conj x) = conj (radial x y) := by
      simp only [radial, map_div₀, map_sub, map_add, map_mul, map_one, mul_comm (conj y)]
    rw [this, conj_re]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eX]; exact columnPoint_reflect h.X
  · rw [eY]; exact columnPoint_reflect h.Y
  · rw [eZ]; exact columnPoint_reflect h.Z
  · rw [eX]; exact (hre _ _).symm ▸ h.reX
  · rw [eY]; exact (hre _ _).symm ▸ h.reY
  · rw [← map_mul, norm_conj, mul_comm]; exact h.product

/-! ### Bounds for the four derivative rows -/

theorem signs : Signs rightQ ∧ Signs leftQ ∧ Signs leftT ∧ Signs rightT := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> norm_num [rightQ, leftQ, leftT, rightT]

/-- The four rows at a point with the limits `L`, for the sheet `S` and the budget `M`. -/
def Rows (L : Limits) (S : Sheet) (M : Fin 9 → ℚ) : Prop :=
  ∀ {J z w b bs f₀ fs : ℂ}, Point L z w → ‖J‖ ≤ (L.density : ℝ) →
    ‖b ^ 4‖ ≤ (L.euler : ℝ) → ‖bs ^ 4‖ ≤ (L.euler : ℝ) →
    ‖f₀‖ ≤ (S.field.scalar : ℝ) → ‖fs‖ ≤ (S.field.scalar : ℝ) →
    ‖sgC J z w b bs f₀ fs‖ ≤ (M 4 : ℝ) ∧ ‖ru2C J z w‖ ≤ (M 7 : ℝ) ∧
      ‖q1C J z w b bs f₀ fs‖ ≤ (M 8 : ℝ) ∧ ‖alphaC J z w b bs f₀ fs‖ ≤ (M 3 : ℝ)

set_option maxHeartbeats 650000 in
theorem rows_qPlus : Rows qPlus rightQ qBudget := by
  intro J z w b bs f fs h hJ hb hbs hf hfs
  exact @rows_of_point qPlus rightQ qBudget J z w b bs f fs rightQ_checks signs.1 h hJ hb hbs hf hfs
set_option maxHeartbeats 650000 in
theorem rows_qMinus : Rows qMinus leftQ qBudget := by
  intro J z w b bs f fs h hJ hb hbs hf hfs
  exact @rows_of_point qMinus leftQ qBudget J z w b bs f fs leftQ_checks signs.2.1 h hJ hb hbs hf hfs
set_option maxHeartbeats 650000 in
theorem rows_tLower : Rows tLower leftT tBudget := by
  intro J z w b bs f fs h hJ hb hbs hf hfs
  exact @rows_of_point tLower leftT tBudget J z w b bs f fs leftT_checks signs.2.2.1 h hJ hb hbs hf hfs
set_option maxHeartbeats 650000 in
theorem rows_tUpper : Rows tUpper rightT tBudget := by
  intro J z w b bs f fs h hJ hb hbs hf hfs
  exact @rows_of_point tUpper rightT tBudget J z w b bs f fs rightT_checks signs.2.2.2 h hJ hb hbs hf hfs

end Bolza.KYBall.KYNativeZDerivativeSheet

#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.sheet_data
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.fieldFactor_le
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.rows_of_point
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.point_of_columns
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.Point.reflect
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.signs
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.rows_qPlus
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.rows_qMinus
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.rows_tLower
#print axioms Bolza.KYBall.KYNativeZDerivativeSheet.rows_tUpper
