/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeProofs
import Bolza.KYBall.KYNativeZSliceArithmetic
import Bolza.KYBall.KYNativeZSlicePolynomialIdentity

/-! Norm bounds for the four derivative rows from the comparisons of the slice sheet.
`polynomialS_le`, `polynomialW_le`: the two derivative flags of `coefficientSum` bound the partial derivatives.
`value_le`: the last comparison of `columnComparisons` bounds the coframe derivative of a column.
`rows_le`: the entries SG, RU2, Q1 and alpha of `products` bound the four rows.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeBounds

open Complex Finset
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplexTrial (radial klein angle polynomialC)
open KYNativeZSliceArithmetic (coefficientSum)
open KYNativeZSlicePolynomialIdentity (eval)
open KYNativeZDerivativeRows

/-! ### The derivative flags of `coefficientSum` -/

private def entry (T : Array (Array ℚ)) (j i : ℕ) : ℚ := (T[j]?.getD #[])[i]?.getD 0

private def width (T : Array (Array ℚ)) (j : ℕ) : ℕ := (T[j]?.getD #[]).size

private theorem fold_guard (n : ℕ) (b : Bool) (f : ℕ → ℚ) (h : b = true → f 0 = 0) :
    (List.range n).foldl (fun a i => if b && i == 0 then a else a + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, sum_range_succ, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.2, h hc.1, add_zero]
    · rfl

private theorem sum_s (T : Array (Array ℚ)) (Y W : ℚ) : coefficientSum T Y W true false =
    ∑ j ∈ range T.size, W ^ j * ∑ i ∈ range (width T j), |entry T j i| * ((i : ℚ) * Y ^ (i - 1)) := by
  unfold coefficientSum
  refine (fold_guard _ false _ (by simp)).trans (sum_congr rfl fun j _ => ?_)
  exact congrArg _ (fold_guard _ true (fun i => |entry T j i| * ((i : ℚ) * Y ^ (i - 1))) (by simp))

private theorem sum_w (T : Array (Array ℚ)) (Y W : ℚ) : coefficientSum T Y W false true =
    ∑ j ∈ range T.size, ((j : ℚ) * W ^ (j - 1)) * ∑ i ∈ range (width T j), |entry T j i| * Y ^ i := by
  unfold coefficientSum
  refine (fold_guard _ true _ (by simp)).trans (sum_congr rfl fun j _ => ?_)
  exact congrArg _ (fold_guard _ false (fun i => |entry T j i| * Y ^ i) (by simp))

/-- The bound of a double sum with separate majorants for the two factors. -/
private theorem double_sum_le (T : Array (Array ℚ)) {u v : ℕ → ℂ} {U V : ℕ → ℚ}
    (hu : ∀ i, ‖u i‖ ≤ (U i : ℝ)) (hv : ∀ j, ‖v j‖ ≤ (V j : ℝ)) :
    ‖∑ j ∈ range T.size, ∑ i ∈ range (width T j), ((entry T j i : ℚ) : ℂ) * u i * v j‖ ≤
      ((∑ j ∈ range T.size, V j * ∑ i ∈ range (width T j), |entry T j i| * U i : ℚ) : ℝ) := by
  push_cast
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have ha : ‖((entry T j i : ℚ) : ℂ)‖ = |((entry T j i : ℚ) : ℝ)| := by
    rw [← ofReal_ratCast, norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, ha, mul_comm ((V j : ℚ) : ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)) (hv j) (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hu i)))

private theorem eval_hasDerivAt (T : Array (Array ℚ)) {S W : ℂ → ℂ} {S' W' x : ℂ}
    (hS : HasDerivAt S S' x) (hW : HasDerivAt W W' x) :
    HasDerivAt (fun x => eval T (S x) (W x))
      ((∑ j ∈ range T.size, ∑ i ∈ range (width T j),
          ((entry T j i : ℚ) : ℂ) * ((i : ℂ) * S x ^ (i - 1)) * W x ^ j) * S' +
        (∑ j ∈ range T.size, ∑ i ∈ range (width T j),
          ((entry T j i : ℚ) : ℂ) * S x ^ i * ((j : ℂ) * W x ^ (j - 1))) * W') x := by
  have h := HasDerivAt.fun_sum (u := range T.size) fun j _ =>
    (HasDerivAt.fun_sum (u := range (width T j)) fun i _ =>
      (hS.fun_pow i).const_mul ((entry T j i : ℚ) : ℂ)).fun_mul (hW.fun_pow j)
  refine h.congr_deriv ?_
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

variable {T : Array (Array ℚ)} {centre : ℂ}

/-- With `ds`, the sum bounds the derivative in the first variable. `hT` is `eval_recentered`. -/
theorem polynomialS_le (hT : ∀ s w, eval T (s - centre) w = polynomialC s w) {s w : ℂ} {Y W : ℚ}
    (hy : ‖s - centre‖ ≤ (Y : ℝ)) (hw : ‖w‖ ≤ (W : ℝ)) :
    ‖polynomialS s w‖ ≤ (coefficientSum T Y W true false : ℝ) := by
  have h₁ := polynomialC_hasDerivAt (hasDerivAt_id s) (hasDerivAt_const s w)
  have h₂ := eval_hasDerivAt T ((hasDerivAt_id s).sub_const centre) (hasDerivAt_const s w)
  simp only [id, hT] at h₁ h₂
  have h := h₁.unique h₂
  simp only [mul_one, mul_zero, add_zero] at h
  rw [h, sum_s]
  refine double_sum_le T (fun i => ?_) (fun j => ?_)
  · rw [norm_mul, norm_pow, norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (Nat.cast_nonneg _)
  · rw [norm_pow]
    push_cast
    exact pow_le_pow_left₀ (norm_nonneg _) hw _

/-- With `dw`, the sum bounds the derivative in the second variable. -/
theorem polynomialW_le (hT : ∀ s w, eval T (s - centre) w = polynomialC s w) {s w : ℂ} {Y W : ℚ}
    (hy : ‖s - centre‖ ≤ (Y : ℝ)) (hw : ‖w‖ ≤ (W : ℝ)) :
    ‖polynomialW s w‖ ≤ (coefficientSum T Y W false true : ℝ) := by
  have h₁ := polynomialC_hasDerivAt (hasDerivAt_const w s) (hasDerivAt_id w)
  have h₂ := eval_hasDerivAt T ((hasDerivAt_const w s).sub_const centre) (hasDerivAt_id w)
  simp only [id, hT] at h₁ h₂
  have h := h₁.unique h₂
  simp only [mul_one, mul_zero, zero_add] at h
  rw [h, sum_w]
  refine double_sum_le T (fun i => ?_) (fun j => ?_)
  · rw [norm_pow]
    push_cast
    exact pow_le_pow_left₀ (norm_nonneg _) hy _
  · rw [norm_mul, norm_pow, norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (Nat.cast_nonneg _)

/-! ### One column -/

theorem two_div {x y : ℂ} (h : 1 + x * y ≠ 0) : 2 / (1 + radial x y) = 1 + x * y := by
  have hr : 1 + radial x y = 2 / (1 + x * y) := by simp only [radial]; field_simp; ring
  rw [hr, div_div_cancel₀ two_ne_zero]

/-- `inverseShift` for the third column. -/
theorem shift_le_of_product {x y : ℂ} {X : ℝ} (h : 1 + x * y ≠ 0) (hX : ‖x * y‖ ≤ X) :
    ‖2 / (1 + radial x y)‖ ≤ 1 + X := by
  rw [two_div h]
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hX])

/-- `inverseShift` for the first two columns, from the lower bound `l` of the real part. -/
theorem shift_le_of_re {r : ℂ} {l v : ℝ} (hl : 0 < l) (hr : l ≤ r.re) (hv : 2 ≤ v * (1 + l)) :
    ‖2 / (1 + r)‖ ≤ v := by
  have h1 : 1 + l ≤ ‖1 + r‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, one_re]; linarith only [hr]
  have hp : 0 < 1 + l := by linarith only [hl]
  rw [norm_div, norm_ofNat, div_le_iff₀ (hp.trans_le h1)]
  have hv0 : 0 ≤ v := by
    by_contra hn
    nlinarith only [hv, hp, not_le.mp hn]
  exact hv.trans (mul_le_mul_of_nonneg_left h1 hv0)

/-- The lower bound `realRadial` of the real part, from the cap of the first argument. -/
theorem re_ge {r : ℂ} {c S l : ℝ} (hr : 0 < r.re)
    (hS : ‖(Real.sqrt 2 : ℂ) * (1 - r ^ 2) - (c : ℂ)‖ ≤ S)
    (hl : c + S ≤ (1 - l ^ 2) * Real.sqrt 2) : l ≤ r.re := by
  have h := (re_le_norm _).trans hS
  have e : ((Real.sqrt 2 : ℂ) * (1 - r ^ 2) - (c : ℂ)).re =
      Real.sqrt 2 * (1 - (r.re ^ 2 - r.im ^ 2)) - c := by
    simp [pow_two, mul_re, sub_re]
  rw [e] at h
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : l ^ 2 ≤ r.re ^ 2 := by
    by_contra hn
    nlinarith only [h, hl, mul_pos hs (sub_pos.mpr (not_le.mp hn)), mul_nonneg hs.le (sq_nonneg r.im)]
  exact le_of_sq_le_sq h2 hr.le

/-- The derivative with the common factor `r`. The bracket is `r * dA/dx` in the notation of the hand bound. -/
theorem trialDeriv_form {x y : ℂ} (h : 1 + x * y ≠ 0) :
    trialDeriv x y = radial x y *
      (2 * (Real.sqrt 2 : ℂ) * radial x y ^ 2 * klein y x * polynomialS (sideC x y) (angle x y ^ 2 / 4) +
        angle x y * (radial x y * (2 * klein x y ^ 3 * (1 + radial x y) -
          klein y x ^ 5 * (2 / (1 + radial x y)))) * polynomialW (sideC x y) (angle x y ^ 2 / 4) / 2 -
        3 / 2 * klein y x * trialPoly x y) := by
  have hr : 1 + radial x y = 2 / (1 + x * y) := by simp only [radial]; field_simp; ring
  have hq : (1 + radial x y) * (1 + radial x y)⁻¹ = 1 :=
    mul_inv_cancel₀ (by rw [hr]; exact div_ne_zero two_ne_zero h)
  have hk : klein x y * klein y x = 1 - radial x y ^ 2 := by
    simp only [klein, radial, mul_comm y x]; field_simp; ring
  have hA : angle x y = (klein x y ^ 4 + klein y x ^ 4) / 2 := rfl
  simp only [trialDeriv, div_eq_mul_inv _ (1 + radial x y)]
  generalize polynomialS (sideC x y) (angle x y ^ 2 / 4) = Ps
  generalize polynomialW (sideC x y) (angle x y ^ 2 / 4) = Pw
  generalize trialPoly x y = P
  generalize (Real.sqrt 2 : ℂ) = s
  generalize (1 + radial x y)⁻¹ = q at hq ⊢
  generalize radial x y = r at hq hk ⊢
  generalize angle x y = A at hA ⊢
  generalize klein x y = k at hk hA ⊢
  generalize klein y x = ks at hk hA ⊢
  linear_combination (-(2 * r ^ 2 * A * Pw * ks * q)) * hA - r ^ 2 * A * Pw * k ^ 3 * q * hk -
    r ^ 2 * A * Pw * k ^ 3 * (1 - r) * hq

theorem norm_root (r : ℂ) : ‖root r‖ ^ 2 = ‖r‖ := by
  rw [← norm_pow]
  exact congrArg norm (cpow_nat_inv_pow r two_ne_zero)

/-- `radialPower` bounds the power 3/2 of the radial factor. -/
theorem root_cube_le {r : ℂ} {d ρ : ℝ} (hd : ‖r‖ ^ 2 ≤ d) (hρ : 0 ≤ ρ) (hP : d ^ 3 ≤ ρ ^ 4) :
    ‖root r‖ ^ 3 ≤ ρ := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hρ (le_trans ?_ hP)
  calc (‖root r‖ ^ 3) ^ 4 = (‖r‖ ^ 2) ^ 3 := by rw [← norm_root r]; ring
    _ ≤ d ^ 3 := pow_le_pow_left₀ (by positivity) hd 3

/-- The caps of one column at one point. The fields are the entries of `ColumnCaps` and `Column`. -/
structure Caps (x y : ℂ) (K F P Ps Pw d R ρ v Φ : ℝ) : Prop where
  denominator : 1 + x * y ≠ 0
  first : ‖klein x y‖ ≤ K
  partner : ‖klein y x‖ ≤ K
  quartic : ‖angle x y‖ ≤ F
  value : ‖trialPoly x y‖ ≤ P
  radialDeriv : ‖polynomialS (sideC x y) (angle x y ^ 2 / 4)‖ ≤ Ps
  angularDeriv : ‖polynomialW (sideC x y) (angle x y ^ 2 / 4)‖ ≤ Pw
  radialSq : ‖radial x y‖ ^ 2 ≤ d
  radial : d ≤ R ^ 2
  radial_nonneg : 0 ≤ R
  power : d ^ 3 ≤ ρ ^ 4
  power_nonneg : 0 ≤ ρ
  shift : ‖2 / (1 + KYNativeZMassComplexTrial.radial x y)‖ ≤ v
  motion : R * (2 * K ^ 3 * (1 + R) + K ^ 5 * v) ≤ Φ

variable {x y : ℂ} {K F P Ps Pw d R ρ v Φ : ℝ}

theorem Caps.swap (h : Caps x y K F P Ps Pw d R ρ v Φ) : Caps y x K F P Ps Pw d R ρ v Φ := by
  have hs : sideC y x = sideC x y := by simp only [sideC, radial_swap x y]
  exact
    { h with
      denominator := by rw [mul_comm]; exact h.denominator
      first := h.partner
      partner := h.first
      quartic := by rw [angle_swap x y]; exact h.quartic
      value := by rw [trialPoly_swap x y]; exact h.value
      radialDeriv := by rw [hs, angle_swap x y]; exact h.radialDeriv
      angularDeriv := by rw [hs, angle_swap x y]; exact h.angularDeriv
      radialSq := by rw [radial_swap x y]; exact h.radialSq
      shift := by rw [radial_swap x y]; exact h.shift }

theorem Caps.trialDeriv_le (h : Caps x y K F P Ps Pw d R ρ v Φ) : ‖trialDeriv x y‖ ≤
    ‖KYNativeZMassComplexTrial.radial x y‖ *
      (2 * 1.4142136 * d * K * Ps + F * Φ * Pw / 2 + 3 / 2 * K * P) := by
  rw [trialDeriv_form h.denominator, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hK : 0 ≤ K := (norm_nonneg _).trans h.first
  have hF : 0 ≤ F := (norm_nonneg _).trans h.quartic
  have hP : 0 ≤ P := (norm_nonneg _).trans h.value
  have hPs : 0 ≤ Ps := (norm_nonneg _).trans h.radialDeriv
  have hd : 0 ≤ d := (sq_nonneg _).trans h.radialSq
  have hv : 0 ≤ v := (norm_nonneg _).trans h.shift
  have hr : ‖KYNativeZMassComplexTrial.radial x y‖ ≤ R :=
    le_of_sq_le_sq (h.radialSq.trans h.radial) h.radial_nonneg
  have hs : ‖(Real.sqrt 2 : ℂ)‖ ≤ 1.4142136 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact Real.sqrt_le_iff.2 (by norm_num)
  have hR1 : ‖1 + KYNativeZMassComplexTrial.radial x y‖ ≤ 1 + R :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hr])
  have hM : ‖KYNativeZMassComplexTrial.radial x y * (2 * klein x y ^ 3 *
      (1 + KYNativeZMassComplexTrial.radial x y) -
        klein y x ^ 5 * (2 / (1 + KYNativeZMassComplexTrial.radial x y)))‖ ≤ Φ := by
    refine le_trans ?_ h.motion
    rw [norm_mul]
    refine mul_le_mul hr ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) h.radial_nonneg
    · rw [norm_mul, norm_mul, norm_pow, norm_ofNat]
      have := pow_le_pow_left₀ (norm_nonneg _) h.first 3
      gcongr
    · rw [norm_mul, norm_pow]
      have := pow_le_pow_left₀ (norm_nonneg _) h.partner 5
      exact mul_le_mul this h.shift (norm_nonneg _) (by positivity)
  have hΦ : 0 ≤ Φ := (norm_nonneg _).trans hM
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_ofNat]
    have := h.radialSq; have := h.partner; have := h.radialDeriv
    gcongr
  · rw [norm_div, norm_mul, norm_mul, norm_ofNat]
    have := h.quartic; have := h.angularDeriv
    gcongr
  · rw [norm_mul, norm_mul, norm_div, norm_ofNat, norm_ofNat]
    have := h.partner; have := h.value
    gcongr

/-- `trial`: the bound of the column value. -/
theorem Caps.trial_le (h : Caps x y K F P Ps Pw d R ρ v Φ) {f : ℝ} (hf : ρ * P ≤ f) :
    ‖root (KYNativeZMassComplexTrial.radial x y) ^ 3 * trialPoly x y‖ ≤ f := by
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (root_cube_le h.radialSq h.power_nonneg h.power) h.value (norm_nonneg _)
    h.power_nonneg).trans hf

/-- `trialDeriv`: the bound of the coframe derivative of the column, with its phase. -/
theorem Caps.deriv_le (h : Caps x y K F P Ps Pw d R ρ v Φ) {phase : ℂ} {p g : ℝ} (hp : ‖phase‖ ≤ p)
    (hg : p * ρ * (2 * 1.4142136 * d * K * Ps + F * Φ * Pw / 2 + 3 / 2 * K * P) ≤ g) :
    ‖root (KYNativeZMassComplexTrial.radial x y) * (phase * trialDeriv x y)‖ ≤ g := by
  refine le_trans ?_ hg
  have hD := h.trialDeriv_le
  set r := KYNativeZMassComplexTrial.radial x y
  set B := 2 * 1.4142136 * d * K * Ps + F * Φ * Pw / 2 + 3 / 2 * K * P
  have hρ := root_cube_le h.radialSq h.power_nonneg h.power
  have hp0 : 0 ≤ p := (norm_nonneg _).trans hp
  have hB : 0 ≤ ‖root r‖ ^ 3 * B := by
    have h1 : 0 ≤ ‖root r‖ * ‖trialDeriv x y‖ := by positivity
    have h2 := mul_le_mul_of_nonneg_left hD (norm_nonneg (root r))
    have e : ‖root r‖ * (‖r‖ * B) = ‖root r‖ ^ 3 * B := by rw [← norm_root r]; ring
    linarith only [h1, h2, e]
  have hB' : ‖root r‖ ^ 3 * B ≤ ρ * B := by
    rcases le_or_gt 0 B with hb | hb
    · exact mul_le_mul_of_nonneg_right hρ hb
    · have h3 : ‖root r‖ ^ 3 = 0 := by
        by_contra hn
        have : 0 < ‖root r‖ ^ 3 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
        nlinarith only [this, hb, hB]
      have hr0 : ‖root r‖ = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h3
      have hF : 0 ≤ F := (norm_nonneg _).trans h.quartic
      have hK : 0 ≤ K := (norm_nonneg _).trans h.first
      have hP : 0 ≤ P := (norm_nonneg _).trans h.value
      have hPs : 0 ≤ Ps := (norm_nonneg _).trans h.radialDeriv
      have hPw : 0 ≤ Pw := (norm_nonneg _).trans h.angularDeriv
      have hd : 0 ≤ d := (sq_nonneg _).trans h.radialSq
      have hv : 0 ≤ v := (norm_nonneg _).trans h.shift
      have hR := h.radial_nonneg
      have hΦ : 0 ≤ Φ := le_trans (by positivity) h.motion
      exact absurd hb (not_lt.mpr (by positivity))
  calc ‖root r * (phase * trialDeriv x y)‖ = ‖phase‖ * (‖root r‖ * ‖trialDeriv x y‖) := by
        rw [norm_mul, norm_mul]; ring
    _ ≤ ‖phase‖ * (‖root r‖ * (‖r‖ * B)) := by gcongr
    _ = ‖phase‖ * (‖root r‖ ^ 3 * B) := by rw [← norm_root r]; ring
    _ ≤ p * (‖root r‖ ^ 3 * B) := mul_le_mul_of_nonneg_right hp hB
    _ ≤ p * (ρ * B) := mul_le_mul_of_nonneg_left hB' hp0
    _ = p * ρ * B := by ring

/-! ### The four rows -/

/-- The two numbers `trial` and `trialDeriv` of a column, for the derivative and its partner. -/
structure Bound (c : Column) (f g : ℝ) : Prop where
  trial : ‖root (radial c.x c.y) ^ 3 * trialPoly c.x c.y‖ ≤ f
  value : ‖c.value‖ ≤ g
  values : ‖c.values‖ ≤ g
  phases : c.phase * c.phases = 1

/-- The comparisons of the sheet give the two numbers. -/
theorem bound_of_caps {c : Column} {p f g : ℝ} (h : Caps c.x c.y K F P Ps Pw d R ρ v Φ)
    (hp : ‖c.phase‖ ≤ p) (hps : ‖c.phases‖ ≤ p) (h1 : c.phase * c.phases = 1) (hf : ρ * P ≤ f)
    (hg : p * ρ * (2 * 1.4142136 * d * K * Ps + F * Φ * Pw / 2 + 3 / 2 * K * P) ≤ g) :
    Bound c f g := by
  refine ⟨h.trial_le hf, h.deriv_le hp hg, ?_, h1⟩
  have := h.swap.deriv_le hps hg
  rwa [radial_swap c.x c.y] at this

variable {c : Column} {f g : ℝ}

theorem Bound.square_le (h : Bound c f g) : ‖c.square‖ ≤ 2 * f * g ∧ ‖c.squares‖ ≤ 2 * f * g := by
  have hs : root (radial c.x c.y) ^ 2 = radial c.x c.y := cpow_nat_inv_pow _ two_ne_zero
  have e₁ : c.square = 2 * (root (radial c.x c.y) ^ 3 * trialPoly c.x c.y) * c.value := by
    simp only [Column.square, Column.value]
    linear_combination -(2 * trialPoly c.x c.y * c.deriv *
      (root (radial c.x c.y) ^ 2 + radial c.x c.y)) * hs
  have e₂ : c.squares = 2 * (root (radial c.x c.y) ^ 3 * trialPoly c.x c.y) * c.values := by
    simp only [Column.squares, Column.values]
    linear_combination -(2 * trialPoly c.x c.y * c.derivs *
      (root (radial c.x c.y) ^ 2 + radial c.x c.y)) * hs
  have hf : 0 ≤ f := (norm_nonneg _).trans h.trial
  constructor
  · rw [e₁, norm_mul, norm_mul, norm_ofNat]
    have := h.trial; have := h.value
    gcongr
  · rw [e₂, norm_mul, norm_mul, norm_ofNat]
    have := h.trial; have := h.values
    gcongr

theorem Bound.gradient_le (h : Bound c f g) : ‖c.gradient‖ ≤ g ^ 2 := by
  rw [gradient_eq h.phases, norm_mul, pow_two]
  exact mul_le_mul h.value h.values (norm_nonneg _) ((norm_nonneg _).trans h.value)

/-- The numbers `a` and `b` of the sheet bound the field components. -/
theorem field_le {β φ : ℂ} {m h a b : ℝ} (hβ : ‖β‖ ≤ m) (hφ : ‖φ‖ ≤ h)
    (ha : h * (1 + m ^ 2) ≤ a) (hb : 2 * h * m ≤ b) :
    (‖fieldX β φ‖ ≤ a ∧ ‖fieldY β φ‖ ≤ a ∧ ‖fieldZ β φ‖ ≤ b) ∧
      (‖fieldXs β φ‖ ≤ a ∧ ‖fieldYs β φ‖ ≤ a ∧ ‖fieldZs β φ‖ ≤ b) := by
  have hh : 0 ≤ h := (norm_nonneg _).trans hφ
  have h2 : ‖β ^ 2‖ ≤ m ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hβ 2
  have hx : ‖φ * (β ^ 2 - 1)‖ ≤ a := by
    refine le_trans ?_ ha
    rw [norm_mul]
    refine mul_le_mul hφ ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hh
    rw [norm_one]; linarith only [h2]
  have hy : ‖I * φ * (1 + β ^ 2)‖ ≤ a := by
    refine le_trans ?_ ha
    rw [norm_mul, norm_mul, norm_I, one_mul]
    refine mul_le_mul hφ ((norm_add_le _ _).trans ?_) (norm_nonneg _) hh
    rw [norm_one]; linarith only [h2]
  have hz : ‖2 * φ * β‖ ≤ b := by
    refine le_trans ?_ hb
    rw [norm_mul, norm_mul, norm_ofNat]
    gcongr
  refine ⟨⟨hx, hy, hz⟩, hx, ?_, hz⟩
  rw [fieldYs, norm_neg]
  exact hy

private theorem sum3 {p q r : ℂ} {A B C : ℝ} (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ B) (hr : ‖r‖ ≤ C) :
    ‖p + q + r‖ ≤ A + B + C :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hq)) hr)

private theorem prod2 {p q : ℂ} {A B : ℝ} (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ B) : ‖p * q‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)

/-- The four bounds are the entries 4 (SG), 7 (RU2), 8 (Q1) and 3 (alpha) of `products`. -/
theorem rows_le {J z w b bs f₀ fs : ℂ} {j f g F G a e : ℝ} (hJ : ‖J‖ ≤ j)
    (hX : Bound (columnX z w) f g) (hY : Bound (columnY z w) f g) (hZ : Bound (columnZ z w) F G)
    (hE : ‖fieldX bs fs‖ ≤ a ∧ ‖fieldY bs fs‖ ≤ a ∧ ‖fieldZ bs fs‖ ≤ e)
    (hEs : ‖fieldXs b f₀‖ ≤ a ∧ ‖fieldYs b f₀‖ ≤ a ∧ ‖fieldZs b f₀‖ ≤ e) :
    ‖sgC J z w b bs f₀ fs‖ ≤ j * (2 * a ^ 2 + e ^ 2) * (2 * g ^ 2 + G ^ 2) ∧
    ‖ru2C J z w‖ ≤ j * (2 * (2 * f * g + 2 * F * G) ^ 2 + 16 * f ^ 2 * g ^ 2) / 3 ∧
    ‖q1C J z w b bs f₀ fs‖ ≤
      j * (4 * a * g * (2 * f * g + 2 * F * G) + 8 * e * f * g * G) / 3 ∧
    ‖alphaC J z w b bs f₀ fs‖ ≤ j * (2 * e * g ^ 2 + 4 * a * g * G) / 3 := by
  have hj : 0 ≤ j := (norm_nonneg _).trans hJ
  obtain ⟨hx, hy, hz⟩ := hE
  obtain ⟨hxs, hys, hzs⟩ := hEs
  have hYZ := (norm_sub_le _ _).trans (add_le_add hY.square_le.1 hZ.square_le.1)
  have hYZs := (norm_sub_le _ _).trans (add_le_add hY.square_le.2 hZ.square_le.2)
  have hZX := (norm_sub_le _ _).trans (add_le_add hZ.square_le.1 hX.square_le.1)
  have hZXs := (norm_sub_le _ _).trans (add_le_add hZ.square_le.2 hX.square_le.2)
  have hXY := (norm_sub_le _ _).trans (add_le_add hX.square_le.1 hY.square_le.1)
  have hXYs := (norm_sub_le _ _).trans (add_le_add hX.square_le.2 hY.square_le.2)
  have h3 : ‖(3 : ℂ)‖ = 3 := norm_ofNat 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hB : ‖fieldSquare b bs f₀ fs‖ ≤ 2 * a ^ 2 + e ^ 2 := by
      have e0 : fieldSquare b bs f₀ fs = fieldX bs fs * fieldXs b f₀ + fieldY bs fs * fieldYs b f₀ +
          fieldZ bs fs * fieldZs b f₀ := by
        simp only [fieldSquare, fieldX, fieldXs, fieldY, fieldYs, fieldZ, fieldZs]
        linear_combination (fs * (1 + bs ^ 2) * f₀ * (1 + b ^ 2)) * I_sq
      rw [e0]
      exact (sum3 (prod2 hx hxs) (prod2 hy hys) (prod2 hz hzs)).trans (le_of_eq (by ring))
    exact prod2 (prod2 hJ hB)
      ((sum3 hX.gradient_le hY.gradient_le hZ.gradient_le).trans (le_of_eq (by ring)))
  · simp only [ru2C]
    rw [norm_div, h3]
    refine div_le_div_of_nonneg_right (prod2 hJ ?_) (by norm_num)
    exact (sum3 (prod2 hYZ hYZs) (prod2 hZX hZXs) (prod2 hXY hXYs)).trans (le_of_eq (by ring))
  · simp only [q1C]
    rw [norm_div, norm_neg, h3]
    refine div_le_div_of_nonneg_right (prod2 hJ ?_) (by norm_num)
    have t (u u' : ℂ) {A : ℝ} (h : ‖u‖ ≤ A) (h' : ‖u'‖ ≤ A) : ‖u + u'‖ ≤ 2 * A :=
      (norm_add_le _ _).trans (by linarith only [h, h'])
    exact (sum3 (t _ _ (prod2 (prod2 hx hX.value) hYZ) (prod2 (prod2 hxs hX.values) hYZs))
      (t _ _ (prod2 (prod2 hy hY.value) hZX) (prod2 (prod2 hys hY.values) hZXs))
      (t _ _ (prod2 (prod2 hz hZ.value) hXY) (prod2 (prod2 hzs hZ.values) hXYs))).trans
        (le_of_eq (by ring))
  · simp only [alphaC]
    rw [norm_div, norm_mul (3 : ℂ), h3, norm_I, mul_one]
    refine div_le_div_of_nonneg_right (prod2 hJ ?_) (by norm_num)
    have t (u u' : ℂ) {A : ℝ} (h : ‖u‖ ≤ A) (h' : ‖u'‖ ≤ A) : ‖u - u'‖ ≤ 2 * A :=
      (norm_sub_le _ _).trans (by linarith only [h, h'])
    exact (sum3 (t _ _ (prod2 (prod2 hz hX.value) hY.value) (prod2 (prod2 hzs hX.values) hY.values))
      (t _ _ (prod2 (prod2 hx hY.value) hZ.value) (prod2 (prod2 hxs hY.values) hZ.values))
      (t _ _ (prod2 (prod2 hy hZ.value) hX.value) (prod2 (prod2 hys hZ.values) hX.values))).trans
        (le_of_eq (by ring))

end Bolza.KYBall.KYNativeZDerivativeBounds
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.polynomialS_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.polynomialW_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.two_div
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.shift_le_of_product
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.shift_le_of_re
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.re_ge
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.trialDeriv_form
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.norm_root
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.root_cube_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Caps.swap
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Caps.trialDeriv_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Caps.trial_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Caps.deriv_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.bound_of_caps
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Bound.square_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.Bound.gradient_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.field_le
#print axioms Bolza.KYBall.KYNativeZDerivativeBounds.rows_le
