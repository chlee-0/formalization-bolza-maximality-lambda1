/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZNineValueRowsSound
import Bolza.KYBall.KYNativeZDerivativeChartTrace
import Bolza.KYBall.KYNativeZDerivativeField

/-! `nineBox` contains the nine real node integrands. `fiveSide` and `nineSide` are the only conditions on the boxes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineRowsSound

open Complex Set
open scoped ComplexConjugate BigOperators
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt SqrtChecked contains_mul contains_square contains_div contains_sqrt
  contains_point)
open KYNativeZNineBox (coefficient rowJet innerJet polynomialJet column phase translated value energy squareJet csub Factors factors
  valueRows nineBox fiveSide nineSide sqrtOk pos valueRows_contains)
open KYNativeZDerivativeRows
open OctagonResidualTrial (coefficients)
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplex (turnPartner turn_partner translate_conj)
open KYNativeZMassComplexTrial (radial klein angle polynomialC)
open KleinDiskCoframe (diskToKlein)
open KleinOctagonSquare (chi)
open OctagonTrialColumns (upsilon swapZX swapDenominator swapDenominator_pos)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum
open private translate_in_disk from Bolza.KYBall.KYNativeZMassComplex

/-! ### Interval rules -/

theorem sub_contains {A B : Interval} {a b : ℝ} (ha : A.Contains a) (hb : B.Contains b) :
    (KYNativeZNineBox.sub A B).Contains (a - b) := by
  simpa only [KYNativeZNineBox.sub, sub_eq_add_neg] using Interval.contains_add ha (Interval.contains_neg hb)

theorem csub_contains {A B : ComplexBox} {a b : ℂ} (ha : A.Contains a) (hb : B.Contains b) :
    (csub A B).Contains (a - b) := ⟨sub_contains ha.1 hb.1, sub_contains ha.2 hb.2⟩

theorem nat_contains (n : ℕ) [n.AtLeastTwo] : (point (OfNat.ofNat n)).Contains (OfNat.ofNat n : ℝ) := by
  simpa only [Rat.cast_ofNat] using contains_point (OfNat.ofNat n)

theorem one_contains : (point 1).Contains (1 : ℝ) := by simpa only [Rat.cast_one] using contains_point 1

theorem zero_contains : (point 0).Contains (0 : ℝ) := by simpa only [Rat.cast_zero] using contains_point 0

theorem ratio_contains (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] :
    (point (OfNat.ofNat m / OfNat.ofNat n)).Contains (OfNat.ofNat m / OfNat.ofNat n : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using contains_point (OfNat.ofNat m / OfNat.ofNat n)

theorem inverse_contains (n : ℕ) [n.AtLeastTwo] : (point (1 / OfNat.ofNat n)).Contains (1 / OfNat.ofNat n : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using contains_point (1 / OfNat.ofNat n)

theorem of_sqrtOk {a : Interval} (h : sqrtOk a = true) : SqrtChecked a := by
  simpa only [sqrtOk, SqrtChecked, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem of_pos {a : Interval} (h : pos a = true) : 0 < a.lo := of_decide_eq_true h

theorem pos_of_contains {a : Interval} {x : ℝ} (hx : a.Contains x) (h : 0 < a.lo) : 0 < x :=
  (by exact_mod_cast h : (0 : ℝ) < (a.lo : ℝ)).trans_le hx.1

/-! ### The two Horner jets -/

def rowReal : ℕ → (ℕ → ℝ) → ℝ → ℝ × ℝ
  | 0, _, _ => (0, 0)
  | n + 1, a, s =>
    let r := rowReal n (fun k => a (k + 1)) s
    (r.1 * s + a 0, r.2 * s + r.1)

theorem rowReal_contains (n : ℕ) {a : ℕ → ℝ} {A : ℕ → Interval} {s : ℝ} {S : Interval}
    (ha : ∀ k, (A k).Contains (a k)) (hs : S.Contains s) :
    (rowJet n A S).1.Contains (rowReal n a s).1 ∧ (rowJet n A S).2.Contains (rowReal n a s).2 := by
  induction n generalizing a A with
  | zero => exact ⟨zero_contains, zero_contains⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun k => ha (k + 1))
    exact ⟨Interval.contains_add (contains_mul h₁ hs) (ha 0), Interval.contains_add (contains_mul h₂ hs) h₁⟩

theorem shift_sum (n : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    (∑ k ∈ Finset.range n, a (k + 1) * ((k : ℝ) * s ^ (k - 1))) * s + ∑ k ∈ Finset.range n, a (k + 1) * s ^ k =
      ∑ k ∈ Finset.range (n + 1), a k * ((k : ℝ) * s ^ (k - 1)) := by
  rw [Finset.sum_range_succ', Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem rowReal_eq (n : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    rowReal n a s = (∑ k ∈ Finset.range n, a k * s ^ k, ∑ k ∈ Finset.range n, a k * ((k : ℝ) * s ^ (k - 1))) := by
  induction n generalizing a with
  | zero => simp [rowReal]
  | succ n ih =>
    simp only [rowReal, ih]
    refine Prod.ext ?_ (shift_sum n a s)
    simp only [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul, pow_succ, ← mul_assoc]

def innerReal : ℕ → ℕ → ℝ → ℝ → ℝ × ℝ × ℝ
  | 0, _, _, _ => (0, 0, 0)
  | n + 1, j, s, w =>
    let r := innerReal n (j + 1) s w
    let c := rowReal (27 - 4 * j) (fun i => (coefficient j i : ℝ)) s
    (r.1 * w + c.1, r.2.1 * w + c.2, r.2.2 * w + r.1)

theorem innerReal_contains (n j : ℕ) {s w : ℝ} {S W : Interval} (hs : S.Contains s) (hw : W.Contains w) :
    (innerJet n j S W).1.Contains (innerReal n j s w).1 ∧ (innerJet n j S W).2.1.Contains (innerReal n j s w).2.1 ∧
      (innerJet n j S W).2.2.Contains (innerReal n j s w).2.2 := by
  induction n generalizing j with
  | zero => exact ⟨zero_contains, zero_contains, zero_contains⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (j + 1)
    obtain ⟨c₁, c₂⟩ := rowReal_contains (27 - 4 * j) (fun i => contains_point (coefficient j i)) hs
    exact ⟨Interval.contains_add (contains_mul h₁ hw) c₁, Interval.contains_add (contains_mul h₂ hw) c₂,
      Interval.contains_add (contains_mul h₃ hw) h₁⟩

theorem innerReal_eq (n j : ℕ) (s w : ℝ) :
    let c := fun m => rowReal (27 - 4 * m) (fun i => (coefficient m i : ℝ)) s
    innerReal n j s w = (∑ m ∈ Finset.range n, (c (j + m)).1 * w ^ m, ∑ m ∈ Finset.range n, (c (j + m)).2 * w ^ m,
      ∑ m ∈ Finset.range n, (c (j + m)).1 * ((m : ℝ) * w ^ (m - 1))) := by
  intro c
  induction n generalizing j with
  | zero => simp [innerReal]
  | succ n ih =>
    have hj (m : ℕ) : j + 1 + m = j + (m + 1) := by omega
    simp only [innerReal, ih, hj]
    refine Prod.ext ?_ (Prod.ext ?_ (shift_sum n (fun m => (c (j + m)).1) w))
    all_goals simp only [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul, pow_succ, ← mul_assoc, add_zero, c]

theorem tables_real (s w : ℝ) :
    let r := innerReal 7 0 (s - 3 / 5) w
    tableC s w = ((4000000000 * r.1 : ℝ) : ℂ) ∧ tableS s w = ((4000000000 * r.2.1 : ℝ) : ℂ) ∧
      tableW s w = ((4000000000 * r.2.2 : ℝ) : ℂ) := by
  intro r
  have hc (j i : ℕ) : (coefficient j i : ℝ) = (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℝ) / 4000000000 := by
    simp only [coefficient, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  have hr : r = _ := innerReal_eq 7 0 (s - 3 / 5) w
  rw [hr]
  simp only [rowReal_eq, hc, Nat.zero_add, tableC, tableS, tableW]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-- `polynomialJet` over the reals. -/
def polyReal (s w : ℝ) : ℝ × ℝ × ℝ :=
  let r := innerReal 7 0 (s - 3 / 5) w
  let k := 2 - s
  let l := 1 - s
  let g := l * k ^ 2 + w
  (g * r.1, -(k * (k + 2 * l)) * r.1 + g * r.2.1, r.1 + g * r.2.2)

theorem polyReal_contains {S W : Interval} {s w : ℝ} (hs : S.Contains s) (hw : W.Contains w) :
    (polynomialJet S W).1.Contains (polyReal s w).1 ∧ (polynomialJet S W).2.1.Contains (polyReal s w).2.1 ∧
      (polynomialJet S W).2.2.Contains (polyReal s w).2.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := innerReal_contains 7 0 (sub_contains hs (ratio_contains 3 5)) hw
  have hk := sub_contains (nat_contains 2) hs
  have hl := sub_contains one_contains hs
  have hg := Interval.contains_add (contains_mul hl (contains_square hk)) hw
  have hgs := Interval.contains_neg (contains_mul hk (Interval.contains_add hk (contains_mul (nat_contains 2) hl)))
  exact ⟨contains_mul hg h₁, Interval.contains_add (contains_mul hgs h₁) (contains_mul hg h₂),
    Interval.contains_add h₁ (contains_mul hg h₃)⟩

theorem polynomial_real (s w : ℝ) : polynomialC s w = ((polyReal s w).1 : ℂ) ∧
    polynomialS s w = ((polyReal s w).2.1 : ℂ) ∧ polynomialW s w = ((polyReal s w).2.2 : ℂ) := by
  obtain ⟨h₁, h₂, h₃⟩ := tables_real s w
  have h₀ : polynomialC s w = ((1 - (s : ℂ)) * (2 - s) ^ 2 + w) / 4000000000 * tableC s w := rfl
  simp only [h₀, polynomialS, polynomialW, h₁, h₂, h₃, polyReal]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### One column -/

/-- The defect root of a disk point. -/
def defect (u : ℂ) : ℝ := (1 - normSq u) / (1 + normSq u)

/-- The real formulas of `column` at the Klein point `(x, y)` with the defect root `e`. -/
def columnReal (x y e : ℝ) : ℝ × ℂ :=
  let a := x ^ 2
  let b := y ^ 2
  let n := a + b
  let v := n ^ 2 - 8 * (a * b)
  let P := polyReal (Real.sqrt 2 * n) (v ^ 2 * (1 / 4))
  let al := 2 * Real.sqrt 2 * (e ^ 2 * P.2.1) - 3 / 2 * P.1
  let be := e ^ 2 * (v * P.2.2 * (1 / 2))
  let g := e * al - 4 * (v * be) / (1 + e)
  let k := 4 * be
  (P.1, ⟨x * (g + k * (a - 3 * b)), y * (k * (3 * a - b) - g)⟩)

theorem one_add_lo {E : Interval} (h : 0 < E.lo) : 0 < ((point 1).add E).lo := by
  have h₁ : (point 1).lo = 1 := by decide +kernel
  change 0 < (point 1).lo + E.lo
  rw [h₁]
  linarith

theorem columnReal_contains {S X Y E : Interval} {x y e : ℝ} (hs : S.Contains (Real.sqrt 2)) (hx : X.Contains x)
    (hy : Y.Contains y) (he : E.Contains e) (hE : 0 < E.lo) :
    (column S X Y E).p.Contains (e * (columnReal x y e).1) ∧ (column S X Y E).g.Contains (columnReal x y e).2 ∧
      (column S X Y E).e.Contains e := by
  have hA := contains_square hx
  have hB := contains_square hy
  have hN := Interval.contains_add hA hB
  have hV := sub_contains (contains_square hN) (contains_mul (nat_contains 8) (contains_mul hA hB))
  obtain ⟨p₁, p₂, p₃⟩ := polyReal_contains (contains_mul hs hN)
    (contains_mul (contains_square hV) (inverse_contains 4))
  have hE2 := contains_square he
  have hal := sub_contains (contains_mul (contains_mul (nat_contains 2) hs) (contains_mul hE2 p₂))
    (contains_mul (ratio_contains 3 2) p₁)
  have hbe := contains_mul hE2 (contains_mul (contains_mul hV p₃) (inverse_contains 2))
  have hg := sub_contains (contains_mul he hal) (contains_div (contains_mul (nat_contains 4) (contains_mul hV hbe))
    (Interval.contains_add one_contains he) (one_add_lo hE))
  have hb := contains_mul (nat_contains 4) hbe
  exact ⟨contains_mul he p₁,
    ⟨contains_mul hx (Interval.contains_add hg (contains_mul hb (sub_contains hA (contains_mul (nat_contains 3) hB)))),
      contains_mul hy (sub_contains (contains_mul hb (sub_contains (contains_mul (nat_contains 3) hA) hB)) hg)⟩, he⟩

/-- On the real square `trialPoly` and `trialDeriv` are the real column formulas. -/
theorem trial_formulas {u : ℂ} (hu : ‖u‖ < 1) :
    let c := columnReal (diskToKlein u).1 (diskToKlein u).2 (defect u)
    trialPoly u (conj u) = (c.1 : ℂ) ∧ trialDeriv u (conj u) = c.2 := by
  intro c
  obtain ⟨e, he, hdef, hR⟩ := radial_real hu
  have hb : (1 + normSq u : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg u)).ne'
  have hde : defect u = e := hdef.symm
  set x := (diskToKlein u).1 with hx
  set y := (diskToKlein u).2 with hy
  have hn : x ^ 2 + y ^ 2 = 1 - e ^ 2 := by
    have h : u.re ^ 2 + u.im ^ 2 = normSq u := by rw [normSq_apply]; ring
    simp only [hx, hy, diskToKlein, hdef]
    field_simp
    linear_combination 4 * h
  have hK : klein u (conj u) = (x : ℂ) + (y : ℂ) * I := by
    rw [klein, mul_conj]
    have hbC : (1 : ℂ) + (normSq u : ℂ) ≠ 0 := by exact_mod_cast hb
    simp only [hx, hy, diskToKlein]
    push_cast
    field_simp
    linear_combination -re_add_im u
  have hK' : klein (conj u) u = (x : ℂ) - (y : ℂ) * I := by
    have h := klein_conj u (conj u)
    rw [conj_conj, hK] at h
    rw [h]
    simp only [map_add, map_mul, conj_ofReal, conj_I]
    ring
  let v : ℝ := (x ^ 2 + y ^ 2) ^ 2 - 8 * (x ^ 2 * y ^ 2)
  have hA : angle u (conj u) = (v : ℂ) := by
    rw [angle, hK, hK']
    simp only [v]
    push_cast
    linear_combination (6 * (x : ℂ) ^ 2 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4 * (I ^ 2 - 1)) * I_sq
  have hS : sideC u (conj u) = ((Real.sqrt 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [sideC, hR, hn]; push_cast; rfl
  have hW : angle u (conj u) ^ 2 / 4 = ((v ^ 2 * (1 / 4) : ℝ) : ℂ) := by
    rw [hA]; push_cast; ring
  obtain ⟨p₁, p₂, p₃⟩ := polynomial_real (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))
  have h₁ : trialPoly u (conj u) = (c.1 : ℂ) := by rw [trialPoly, hS, hW, p₁]; rfl
  refine ⟨h₁, ?_⟩
  have hc : c.2 = (((x * ((e * (2 * Real.sqrt 2 * (e ^ 2 * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.1) -
        3 / 2 * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).1) -
        4 * (v * (e ^ 2 * (v * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.2 * (1 / 2)))) / (1 + e)) +
        4 * (e ^ 2 * (v * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.2 * (1 / 2))) * (x ^ 2 - 3 * y ^ 2)) : ℝ) : ℂ) +
      ((y * (4 * (e ^ 2 * (v * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.2 * (1 / 2))) * (3 * x ^ 2 - y ^ 2) -
        (e * (2 * Real.sqrt 2 * (e ^ 2 * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.1) -
        3 / 2 * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).1) -
        4 * (v * (e ^ 2 * (v * (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.2 * (1 / 2)))) / (1 + e))) : ℝ) : ℂ) * I) := by
    simp only [c, hde]
    exact mk_eq_add_mul_I _ _
  rw [hc]
  simp only [trialDeriv, trialPoly, hS, hW, p₁, p₂, p₃, hR, hK, hK']
  rw [hA]
  generalize (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).1 = P
  generalize (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.1 = Ps
  generalize (polyReal (Real.sqrt 2 * (x ^ 2 + y ^ 2)) (v ^ 2 * (1 / 4))).2.2 = Pw
  generalize v = V
  push_cast
  simp only [div_eq_mul_inv]
  linear_combination (2 * (e : ℂ) ^ 2 * V * Pw * (3 * (x : ℂ) * (y : ℂ) ^ 2 + (y : ℂ) ^ 3 * I)) * I_sq

/-- The column of the box program contains the column `c` of the derivative rows, and `f` is the trial square. -/
structure Sound (B : KYNativeZNineBox.Column) (c : KYNativeZDerivativeRows.Column) (f : ℝ) (e p : ℝ) (g : ℂ) : Prop where
  pos : 0 < e
  e_mem : B.e.Contains e
  p_mem : B.p.Contains p
  g_mem : B.g.Contains g
  value_eq : c.value = (Real.sqrt e : ℂ) * g
  square_eq : c.square = g * ((2 * (e * p) : ℝ) : ℂ)
  trial_eq : f = e * p ^ 2

theorem sound_of_trace {B : KYNativeZNineBox.Column} {c : KYNativeZDerivativeRows.Column} (h : Trace c)
    (he : B.e.Contains (defect c.x))
    (hp : B.p.Contains (defect c.x * (columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 (defect c.x)).1))
    (hg : B.g.Contains ((columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 (defect c.x)).2 * c.phase)) :
    Sound B c (diskTrial c.x ^ 2) (defect c.x)
      (defect c.x * (columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 (defect c.x)).1)
      ((columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 (defect c.x)).2 * c.phase) := by
  obtain ⟨e, he₀, hdef, hR⟩ := radial_real h.disk
  obtain ⟨hP, hD⟩ := trial_formulas h.disk
  have hde : defect c.x = e := hdef.symm
  have hr : root (e : ℂ) = (Real.sqrt e : ℂ) := by rw [root_ofReal he₀.le, Real.sqrt_eq_rpow]; norm_num
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he₀.le
  have hT := trial_real h.disk
  rw [hR, hr, hP] at hT
  have hT' : diskTrial c.x = Real.sqrt e ^ 3 * (columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 (defect c.x)).1 := by
    exact_mod_cast hT.symm
  refine ⟨by rw [hde]; exact he₀, he, hp, hg, ?_, ?_, ?_⟩
  · rw [KYNativeZDerivativeRows.Column.value, KYNativeZDerivativeRows.Column.deriv, h.y_eq, hR, hr, hD, hde]; ring
  · rw [KYNativeZDerivativeRows.Column.square, KYNativeZDerivativeRows.Column.deriv, h.y_eq, hR, hP, hD, hde]; push_cast; ring
  · rw [hT', hde]
    linear_combination ((Real.sqrt e ^ 2) ^ 2 + Real.sqrt e ^ 2 * e + e ^ 2) *
      (columnReal (diskToKlein c.x).1 (diskToKlein c.x).2 e).1 ^ 2 * hs

/-! ### The three columns -/

theorem phase_contains {V A B : Interval} {v : ℝ} {y : ℂ} (hv : V.Contains v) (ha : A.Contains y.re) (hb : B.Contains y.im)
    (h : 0 < ((⟨KYNativeZNineBox.sub (point 1) (mul V A), mul V B⟩ : ComplexBox)).normSq.lo) :
    (phase V A B).Contains ((1 - (v : ℂ) * conj y) / (1 - (v : ℂ) * y)) := by
  have hD : (⟨KYNativeZNineBox.sub (point 1) (mul V A), mul V B⟩ : ComplexBox).Contains (1 - (v : ℂ) * conj y) := by
    refine ⟨?_, ?_⟩
    · convert sub_contains one_contains (contains_mul hv ha) using 1
      simp [sub_re, mul_re]
    · convert contains_mul hv hb using 1
      simp [sub_im, mul_im]
  have hN := ComplexBox.contains_normSq hD
  have h₀ := pos_of_contains hN h
  have hc : conj (1 - (v : ℂ) * conj y) = 1 - (v : ℂ) * y := by
    simp only [map_sub, map_one, map_mul, conj_ofReal, conj_conj]
  have hz : 1 - (v : ℂ) * conj y ≠ 0 := normSq_pos.mp h₀
  have hz' : 1 - (v : ℂ) * y ≠ 0 := by rw [← hc]; exact (map_ne_zero _).mpr hz
  have hr := ComplexBox.contains_scaleBy (ComplexBox.contains_square hD) (contains_div one_contains hN h)
  have he : (1 - (v : ℂ) * conj y) / (1 - (v : ℂ) * y) =
      (1 - (v : ℂ) * conj y) ^ 2 * ((1 / normSq (1 - (v : ℂ) * conj y) : ℝ) : ℂ) := by
    push_cast
    rw [← mul_conj, hc]
    field_simp
  rw [he]
  exact hr

theorem defect_nonneg {u : ℂ} (hu : ‖u‖ < 1) : 0 < defect u := by
  obtain ⟨e, he, hd, -⟩ := radial_real hu
  rw [defect, ← hd]; exact he

/-- Klein point and defect root of the translated disk point, in the form of `translated`. -/
theorem translate_readout {z : ℂ} (hz : ‖z‖ < 1) :
    let k := diskToKlein z
    let n := 1 - upsilon * k.1
    0 < n ∧ (diskToKlein (translate z)).1 = (k.1 - upsilon) / n ∧ (diskToKlein (translate z)).2 = chi * k.2 / n ∧
      defect (translate z) = chi * defect z / n := by
  intro k n
  have he := defect_nonneg hz
  have hk : d k = defect z ^ 2 := KYNativeZMassRealGeometry.klein_defect z
  have hd : 0 < d k := by rw [hk]; exact pow_pos he 2
  have hn : 0 < swapDenominator k := swapDenominator_pos hd
  have hT : diskToKlein (translate z) = (-(swapZX k).1, (swapZX k).2) := KYNativeZMassTranslate.readout z hz
  have hχ : 0 < chi := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [hT]
    change -((upsilon - k.1) / n) = _
    rw [← neg_div, neg_sub]
  · rw [hT]; rfl
  · have h₁ : d (diskToKlein (translate z)) = defect (translate z) ^ 2 :=
      KYNativeZMassRealGeometry.klein_defect (translate z)
    have h₂ : d (diskToKlein (translate z)) = d (swapZX k) := by rw [hT]; simp only [d]; ring
    have h₃ := KYNativeZMassRealGeometry.translated_defect k hd hk
    refine (sq_eq_sq₀ (defect_nonneg (translate_in_disk hz)).le (div_pos (mul_pos hχ he) hn).le).mp ?_
    rw [← h₁, h₂, h₃]

theorem translated_contains {S C V X Y E : Interval} {F : ComplexBox} {z p : ℂ} (hz : ‖z‖ < 1)
    (hs : S.Contains (Real.sqrt 2)) (hc : C.Contains chi) (hv : V.Contains upsilon) (hx : X.Contains (diskToKlein z).1)
    (hy : Y.Contains (diskToKlein z).2) (he : E.Contains (defect z)) (hF : F.Contains p)
    (hn : 0 < (KYNativeZMassColumnBox.translatedDenominator V X).lo)
    (hE : 0 < (div (mul C E) (KYNativeZMassColumnBox.translatedDenominator V X)).lo) :
    let u := translate z
    let r := columnReal (diskToKlein u).1 (diskToKlein u).2 (defect u)
    (translated S C V X Y E F).e.Contains (defect u) ∧ (translated S C V X Y E F).p.Contains (defect u * r.1) ∧
      (translated S C V X Y E F).g.Contains (r.2 * p) := by
  intro u r
  obtain ⟨-, h₁, h₂, h₃⟩ := translate_readout hz
  have hN : (KYNativeZMassColumnBox.translatedDenominator V X).Contains (1 - upsilon * (diskToKlein z).1) := by
    simpa only [KYNativeZMassColumnBox.translatedDenominator, sub_eq_add_neg] using
      Interval.contains_add one_contains (Interval.contains_neg (contains_mul hv hx))
  have hX := contains_div (sub_contains hx hv) hN hn
  have hY := contains_div (contains_mul hc hy) hN hn
  have hE' := contains_div (contains_mul hc he) hN hn
  rw [← h₁] at hX
  rw [← h₂] at hY
  rw [← h₃] at hE'
  obtain ⟨a, b, c⟩ := columnReal_contains hs hX hY hE' hE
  exact ⟨c, a, ComplexBox.contains_mul b hF⟩

/-! ### The common factors -/

open KYNativeZChart (branch disk length)
open KYInverseSchwarzRows (lowerEuler)
open KYNativeZDiskBox (lengthBox lengthInput onePlusLength rootInput branchBox diskBox diskDenInput)
open KYNativeZGaussSeriesBox (lowerBox upperBox lower_contains upper_contains)
open KYNativeZMassColumnBox (translatedDenominator)
open KYNativeZMassBox (sqrtTwo chiBox upsilonInput upsilonBox argBox minusArgBox)

/-- The density without the Euler factor and the metric factor. -/
def density0 (c q t : ℝ) : ℝ :=
  192 * q / (Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) * (c * Real.sqrt (normSq (1 - branch q t ^ 4))))

/-- What `factors` contains. -/
structure FactorsSound (v : Factors) (c q t : ℝ) : Prop where
  disk_lt : ‖disk c q t‖ < 1
  z : v.z.Contains (branch q t)
  h : v.h.Contains (lowerEuler (branch q t ^ 4))
  disk : v.disk.Contains (disk c q t)
  kleinX : v.kleinX.Contains (diskToKlein (KYNativeZChart.disk c q t)).1
  kleinY : v.kleinY.Contains (diskToKlein (KYNativeZChart.disk c q t)).2
  root : v.root.Contains (defect (KYNativeZChart.disk c q t))
  density0 : v.density0.Contains (density0 c q t)
  density : v.density.Contains (KYNativeZNineRowsSound.density0 c q t /
    (normSq (lowerEuler (branch q t ^ 4)) ^ 2 * (1 - normSq (KYNativeZChart.disk c q t)) ^ 2))
  fieldDensity : v.fieldDensity.Contains (2 * KYNativeZNineRowsSound.density0 c q t *
    ((1 - normSq (KYNativeZChart.disk c q t)) ^ 2 * normSq (lowerEuler (branch q t ^ 4)) ^ 2 * (1 + normSq (branch q t)) ^ 2))
  euler_pos : 0 < v.h.normSq.lo

theorem constants_contain (h₂ : SqrtChecked (point 2)) (hU : SqrtChecked upsilonInput) :
    sqrtTwo.Contains (Real.sqrt 2) ∧ chiBox.Contains chi ∧ upsilonBox.Contains upsilon := by
  have hs := contains_sqrt (nat_contains 2) h₂
  have hc : chiBox.Contains chi := sub_contains hs one_contains
  refine ⟨hs, hc, ?_⟩
  have heq : 1 - chi ^ 2 = 2 * chi := by
    unfold chi
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [upsilon, heq, upsilonBox, upsilonInput] using contains_sqrt (contains_mul (nat_contains 2) hc) hU

theorem factors_sound {Q T C : Interval} {q t c : ℝ} (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hq01 : q ∈ Icc (0 : ℝ) 1) (ht01 : t ∈ Icc (0 : ℝ) 1) (checks : fiveSide Q T C = true) :
    FactorsSound (factors Q T C) c q t := by
  simp only [fiveSide, Bool.and_eq_true, and_assoc] at checks
  obtain ⟨-, -, hLen, hD, hRe, hRn, hRr, hRd, hCD, hCDpos, hH, hxlt, hipos, -, -, hm, hw₁, hden, hden'⟩ := checks
  have hb := KYNativeZDiskBox.branch_contains hq ht (of_sqrtOk hLen) (of_pos hD)
  have hw : (argBox Q T).Contains (branch q t ^ 4) := by
    simpa only [argBox, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      ComplexBox.contains_square (ComplexBox.contains_square hb)
  have hRad := KYNativeZGaussGeometry.argument_norm_le hq01 ht01
  have hl := lower_contains hw hRad
  have hz := KYNativeZDiskBox.disk_contains hq ht hc hl (upper_contains hw hRad) (of_sqrtOk hLen)
    ⟨of_pos hRe, of_sqrtOk hRn, of_sqrtOk hRr, of_pos hRd⟩ (of_sqrtOk hCD) (of_pos hCDpos) (of_pos hH)
  have hx := ComplexBox.contains_normSq hz
  have hv : normSq (disk c q t) < 1 := hx.2.trans_lt (by exact_mod_cast of_decide_eq_true hxlt)
  have hnorm : ‖disk c q t‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [normSq_eq_norm_sq, one_pow] using hv
  have hi := Interval.contains_add one_contains hx
  have hMinus : (minusArgBox (argBox Q T)).Contains (1 - branch q t ^ 4) := by
    refine ⟨?_, ?_⟩
    · simpa only [minusArgBox, sub_re, one_re, sub_eq_add_neg, add_re, neg_re] using
        Interval.contains_add one_contains (Interval.contains_neg hw.1)
    · simpa only [minusArgBox, sub_im, one_im, zero_sub] using Interval.contains_neg hw.2
  have hLenBox := KYNativeZDiskBox.length_contains hq ht (of_sqrtOk hLen)
  have hDen := contains_mul (contains_mul (contains_mul
    (contains_sqrt (Interval.contains_add one_contains (contains_square ht)) (of_sqrtOk hm)) hLenBox)
    (Interval.contains_add one_contains hLenBox))
    (contains_mul hc (contains_sqrt (ComplexBox.contains_normSq hMinus) (of_sqrtOk hw₁)))
  have hJ := contains_div (contains_mul (nat_contains 192) hq) hDen (of_pos hden)
  have hr := contains_square (sub_contains one_contains hx)
  have hh := contains_square (ComplexBox.contains_normSq hl)
  exact {
    disk_lt := hnorm
    z := hb
    h := hl
    disk := hz
    kleinX := contains_div (contains_mul (nat_contains 2) hz.1) hi (of_pos hipos)
    kleinY := contains_div (contains_mul (nat_contains 2) hz.2) hi (of_pos hipos)
    root := contains_div (sub_contains one_contains hx) hi (of_pos hipos)
    density0 := hJ
    density := contains_div hJ (contains_mul hh hr) (of_pos hden')
    fieldDensity := contains_mul (contains_mul (nat_contains 2) hJ) (contains_mul (contains_mul hr hh)
      (contains_square (Interval.contains_add one_contains (ComplexBox.contains_normSq hb))))
    euler_pos := of_pos hH }

/-! ### The rows -/

/-- The box rows from the factors and the three columns: the last part of `nineBox`. -/
def rowsBox (t : Factors) (cx cy cz : KYNativeZNineBox.Column) : List Interval :=
  let z2 := t.z.square
  let phi := (t.h.conjugate.square.scaleBy (div (point 1) t.h.normSq)).square
  let fx := phi.mul ⟨KYNativeZNineBox.sub z2.re (point 1), z2.im.neg⟩
  let fy := phi.mul ⟨z2.im, (point 1).add z2.re⟩
  let fz := phi.mul ⟨mul (point 2) t.z.re, (mul (point 2) t.z.im).neg⟩
  let ex := sqrt cx.e
  let ey := sqrt cy.e
  let ez := sqrt cz.e
  let dx := csub (squareJet cy) (squareJet cz)
  let dy := csub (squareJet cz) (squareJet cx)
  let dz := csub (squareJet cx) (squareJet cy)
  let third := point (1 / 3)
  let k := mul (mul (point 2) t.density0) third
  let al := ((mul (mul ey ez) (fx.mul (cy.g.mul cz.g)).im).add (mul (mul ez ex) (fy.mul (cz.g.mul cx.g)).im)).add
    (mul (mul ex ey) (fz.mul (cx.g.mul cy.g)).im)
  let q1 := ((mul ex (fx.mul (cx.g.mul dx)).re).add (mul ey (fy.mul (cy.g.mul dy)).re)).add
    (mul ez (fz.mul (cz.g.mul dz)).re)
  let F := ((value cx).add (value cy)).add (value cz)
  let U := ((square (KYNativeZNineBox.sub (value cy) (value cz))).add
    (square (KYNativeZNineBox.sub (value cz) (value cx)))).add (square (KYNativeZNineBox.sub (value cx) (value cy)))
  [mul t.density (square F), mul (mul t.density F) third, mul t.fieldDensity third, mul k al,
    mul t.fieldDensity (((energy cx).add (energy cy)).add (energy cz)), mul t.fieldDensity F, mul (mul t.density U) third,
    mul (mul t.density ((dx.normSq.add dy.normSq).add dz.normSq)) third, (mul k q1).neg]

/-- The three column boxes of `nineBox`. -/
def boxX (t : Factors) : KYNativeZNineBox.Column :=
  translated sqrtTwo chiBox upsilonBox t.kleinX t.kleinY t.root (phase (sqrt chiBox) t.disk.re t.disk.im)
def boxY (t : Factors) : KYNativeZNineBox.Column :=
  let h := div sqrtTwo (point 2)
  translated sqrtTwo chiBox upsilonBox (mul (t.kleinX.add t.kleinY) h) (mul (KYNativeZNineBox.sub t.kleinY t.kleinX) h) t.root
    ((phase (sqrt chiBox) (mul (t.disk.re.add t.disk.im) h) (mul (KYNativeZNineBox.sub t.disk.im t.disk.re) h)).mul ⟨h, h.neg⟩)
def boxZ (t : Factors) : KYNativeZNineBox.Column := column sqrtTwo t.kleinX t.kleinY t.root

theorem nineBox_eq (Q T C : Interval) :
    nineBox Q T C = rowsBox (factors Q T C) (boxX (factors Q T C)) (boxY (factors Q T C)) (boxZ (factors Q T C)) := rfl

theorem squareJet_contains {B : KYNativeZNineBox.Column} {c f e p g} (h : Sound B c f e p g) :
    (squareJet B).Contains c.square := by
  rw [h.square_eq]
  exact ComplexBox.contains_scaleBy h.g_mem (contains_mul (nat_contains 2) (contains_mul h.e_mem h.p_mem))

theorem value_contains {B : KYNativeZNineBox.Column} {c f e p g} (h : Sound B c f e p g) : (value B).Contains f := by
  rw [h.trial_eq]
  exact contains_mul h.e_mem (contains_square h.p_mem)

theorem energy_contains {B : KYNativeZNineBox.Column} {c f e p g} (h : Sound B c f e p g) :
    (energy B).Contains (normSq c.value) := by
  have he : normSq c.value = e * normSq g := by
    rw [h.value_eq, map_mul, normSq_ofReal, Real.mul_self_sqrt h.pos.le]
  rw [he]
  exact contains_mul h.e_mem (ComplexBox.contains_normSq h.g_mem)

/-- The product of density and field factor: the powers of the metric factor cancel. -/
theorem field_cancel {J₀ r : ℝ} {H : ℂ} (hH : H ≠ 0) (hr : r ≠ 0) :
    ((J₀ / (normSq H ^ 2 * r ^ 2) : ℝ) : ℂ) * conj ((r : ℂ) ^ 2 * H ^ 4) =
      (J₀ : ℂ) * (conj H ^ 2 * ((1 / normSq H : ℝ) : ℂ)) ^ 2 := by
  have hH' : conj H ≠ 0 := (map_ne_zero _).mpr hH
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  simp only [map_mul, map_pow, conj_ofReal]
  push_cast
  rw [← mul_conj]
  field_simp

/-- The nine real integrands for the density `J`, the branch value `b`, the field factor `f`, the three derivative columns
and the three trial squares. The rows 3, 4, 7, 8 are `alphaReal`, `sgReal`, `ru2Real`, `q1Real`. -/
def rowsReal (J : ℝ) (b f : ℂ) (X Y Z X2 Y2 Z2 : ℂ) (x y z : ℝ) : List ℝ :=
  let F := x + y + z
  let S := J * (2 * normSq f * (1 + normSq b) ^ 2)
  [J * F ^ 2, J * F * (1 / 3), S * (1 / 3),
    2 * J / 3 * (fieldZ (conj b) (conj f) * X * Y + fieldX (conj b) (conj f) * Y * Z + fieldY (conj b) (conj f) * Z * X).im,
    S * (normSq X + normSq Y + normSq Z), S * F, J * ((y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2) * (1 / 3),
    J * (normSq (Y2 - Z2) + normSq (Z2 - X2) + normSq (X2 - Y2)) / 3,
    -(2 * J / 3) * (fieldX (conj b) (conj f) * X * (Y2 - Z2) + fieldY (conj b) (conj f) * Y * (Z2 - X2) +
      fieldZ (conj b) (conj f) * Z * (X2 - Y2)).re]

theorem rowsBox_contains {t : Factors} {Bx By Bz : KYNativeZNineBox.Column} {cx cy cz : KYNativeZDerivativeRows.Column}
    {x y z ex ey ez px py pz J₀ r : ℝ} {gx gy gz b H : ℂ}
    (hx : Sound Bx cx x ex px gx) (hy : Sound By cy y ey py gy) (hz : Sound Bz cz z ez pz gz)
    (sx : SqrtChecked Bx.e) (sy : SqrtChecked By.e) (sz : SqrtChecked Bz.e)
    (hb : t.z.Contains b) (hH : t.h.Contains H) (hHpos : 0 < t.h.normSq.lo) (hr : 0 < r) (h₀ : t.density0.Contains J₀)
    (hJ : t.density.Contains (J₀ / (normSq H ^ 2 * r ^ 2)))
    (hS : t.fieldDensity.Contains (2 * J₀ * (r ^ 2 * normSq H ^ 2 * (1 + normSq b) ^ 2))) :
    List.Forall₂ Interval.Contains (rowsBox t Bx By Bz)
      (rowsReal (J₀ / (normSq H ^ 2 * r ^ 2)) b ((r : ℂ) ^ 2 * H ^ 4) cx.value cy.value cz.value cx.square cy.square cz.square
        x y z) := by
  have hNorm := ComplexBox.contains_normSq hH
  have hNpos := pos_of_contains hNorm hHpos
  have hH₀ : H ≠ 0 := normSq_pos.mp hNpos
  have hcancel := field_cancel (J₀ := J₀) hH₀ hr.ne'
  set J := J₀ / (normSq H ^ 2 * r ^ 2) with hJdef
  set f : ℂ := (r : ℂ) ^ 2 * H ^ 4 with hf
  have hSeq : J * (2 * normSq f * (1 + normSq b) ^ 2) = 2 * J₀ * (r ^ 2 * normSq H ^ 2 * (1 + normSq b) ^ 2) := by
    have hn : normSq f = r ^ 4 * normSq H ^ 4 := by
      rw [hf, map_mul, map_pow, map_pow, normSq_ofReal]; ring
    rw [hn, hJdef]
    field_simp
  have hThird := inverse_contains 3
  have hF := Interval.contains_add (Interval.contains_add (value_contains hx) (value_contains hy)) (value_contains hz)
  have hU := Interval.contains_add (Interval.contains_add
    (contains_square (sub_contains (value_contains hy) (value_contains hz)))
    (contains_square (sub_contains (value_contains hz) (value_contains hx))))
    (contains_square (sub_contains (value_contains hx) (value_contains hy)))
  have hk := contains_mul (contains_mul (nat_contains 2) h₀) hThird
  have hb2 := ComplexBox.contains_square hb
  have hphi := ComplexBox.contains_square (ComplexBox.contains_scaleBy (ComplexBox.contains_square (ComplexBox.contains_conj hH))
    (contains_div one_contains hNorm hHpos))
  set φ : ℂ := (conj H ^ 2 * ((1 / normSq H : ℝ) : ℂ)) ^ 2 with hφ
  have hfx := ComplexBox.contains_mul hphi (b := ⟨KYNativeZNineBox.sub t.z.square.re (point 1), t.z.square.im.neg⟩)
    (w := conj b ^ 2 - 1) (by
      refine ⟨?_, ?_⟩
      · rw [← map_pow, sub_re, conj_re, one_re]; exact sub_contains hb2.1 one_contains
      · rw [← map_pow, sub_im, conj_im, one_im, sub_zero]; exact Interval.contains_neg hb2.2)
  have hfy := ComplexBox.contains_mul hphi (b := ⟨t.z.square.im, (point 1).add t.z.square.re⟩)
    (w := I * (1 + conj b ^ 2)) (by
      refine ⟨?_, ?_⟩
      · convert hb2.2 using 1
        rw [← map_pow, I_mul_re, add_im, one_im, zero_add, conj_im, neg_neg]
      · convert Interval.contains_add one_contains hb2.1 using 1
        rw [← map_pow, I_mul_im, add_re, one_re, conj_re])
  have hfz := ComplexBox.contains_mul hphi (b := ⟨mul (point 2) t.z.re, (mul (point 2) t.z.im).neg⟩)
    (w := 2 * conj b) (by
      refine ⟨?_, ?_⟩
      · convert contains_mul (nat_contains 2) hb.1 using 1
        simp
      · convert Interval.contains_neg (contains_mul (nat_contains 2) hb.2) using 1
        simp)
  have hex := contains_sqrt hx.e_mem sx
  have hey := contains_sqrt hy.e_mem sy
  have hez := contains_sqrt hz.e_mem sz
  have hdx := csub_contains (squareJet_contains hy) (squareJet_contains hz)
  have hdy := csub_contains (squareJet_contains hz) (squareJet_contains hx)
  have hdz := csub_contains (squareJet_contains hx) (squareJet_contains hy)
  have hal := contains_mul hk (Interval.contains_add (Interval.contains_add
    (contains_mul (contains_mul hey hez) (ComplexBox.contains_mul hfx (ComplexBox.contains_mul hy.g_mem hz.g_mem)).2)
    (contains_mul (contains_mul hez hex) (ComplexBox.contains_mul hfy (ComplexBox.contains_mul hz.g_mem hx.g_mem)).2))
    (contains_mul (contains_mul hex hey) (ComplexBox.contains_mul hfz (ComplexBox.contains_mul hx.g_mem hy.g_mem)).2))
  have hq1 := Interval.contains_neg (contains_mul hk (Interval.contains_add (Interval.contains_add
    (contains_mul hex (ComplexBox.contains_mul hfx (ComplexBox.contains_mul hx.g_mem hdx)).1)
    (contains_mul hey (ComplexBox.contains_mul hfy (ComplexBox.contains_mul hy.g_mem hdy)).1))
    (contains_mul hez (ComplexBox.contains_mul hfz (ComplexBox.contains_mul hz.g_mem hdz)).1)))
  have hru := contains_mul (contains_mul hJ (Interval.contains_add (Interval.contains_add
    (ComplexBox.contains_normSq hdx) (ComplexBox.contains_normSq hdy)) (ComplexBox.contains_normSq hdz))) hThird
  have hSG := contains_mul hS (Interval.contains_add (Interval.contains_add
    (energy_contains hx) (energy_contains hy)) (energy_contains hz))
  have eal : 2 * J / 3 * (fieldZ (conj b) (conj f) * cx.value * cy.value + fieldX (conj b) (conj f) * cy.value * cz.value +
      fieldY (conj b) (conj f) * cz.value * cx.value).im =
      2 * J₀ * (1 / 3) * (Real.sqrt ey * Real.sqrt ez * (φ * (conj b ^ 2 - 1) * (gy * gz)).im +
        Real.sqrt ez * Real.sqrt ex * (φ * (I * (1 + conj b ^ 2)) * (gz * gx)).im +
        Real.sqrt ex * Real.sqrt ey * (φ * (2 * conj b) * (gx * gy)).im) := by
    have h := congrArg (fun w : ℂ => 2 / 3 * w.im) (show (J : ℂ) * (fieldZ (conj b) (conj f) * cx.value * cy.value +
        fieldX (conj b) (conj f) * cy.value * cz.value + fieldY (conj b) (conj f) * cz.value * cx.value) =
      (J₀ : ℂ) * (((Real.sqrt ey * Real.sqrt ez : ℝ) : ℂ) * (φ * (conj b ^ 2 - 1) * (gy * gz)) +
        ((Real.sqrt ez * Real.sqrt ex : ℝ) : ℂ) * (φ * (I * (1 + conj b ^ 2)) * (gz * gx)) +
        ((Real.sqrt ex * Real.sqrt ey : ℝ) : ℂ) * (φ * (2 * conj b) * (gx * gy))) by
      rw [hx.value_eq, hy.value_eq, hz.value_eq]
      simp only [fieldX, fieldY, fieldZ, ofReal_mul]
      linear_combination ((2 * conj b) * (Real.sqrt ex * gx) * (Real.sqrt ey * gy) +
        (conj b ^ 2 - 1) * (Real.sqrt ey * gy) * (Real.sqrt ez * gz) +
        I * (1 + conj b ^ 2) * (Real.sqrt ez * gz) * (Real.sqrt ex * gx)) * hcancel)
    simp only [im_ofReal_mul, add_im] at h ⊢
    linear_combination h
  have eq1 : -(2 * J / 3) * (fieldX (conj b) (conj f) * cx.value * (cy.square - cz.square) +
      fieldY (conj b) (conj f) * cy.value * (cz.square - cx.square) +
      fieldZ (conj b) (conj f) * cz.value * (cx.square - cy.square)).re =
      -(2 * J₀ * (1 / 3) * (Real.sqrt ex * (φ * (conj b ^ 2 - 1) * (gx * (cy.square - cz.square))).re +
        Real.sqrt ey * (φ * (I * (1 + conj b ^ 2)) * (gy * (cz.square - cx.square))).re +
        Real.sqrt ez * (φ * (2 * conj b) * (gz * (cx.square - cy.square))).re)) := by
    have h := congrArg (fun w : ℂ => 2 / 3 * w.re) (show (J : ℂ) * (fieldX (conj b) (conj f) * cx.value * (cy.square - cz.square) +
        fieldY (conj b) (conj f) * cy.value * (cz.square - cx.square) +
        fieldZ (conj b) (conj f) * cz.value * (cx.square - cy.square)) =
      (J₀ : ℂ) * ((Real.sqrt ex : ℂ) * (φ * (conj b ^ 2 - 1) * (gx * (cy.square - cz.square))) +
        (Real.sqrt ey : ℂ) * (φ * (I * (1 + conj b ^ 2)) * (gy * (cz.square - cx.square))) +
        (Real.sqrt ez : ℂ) * (φ * (2 * conj b) * (gz * (cx.square - cy.square)))) by
      rw [hx.value_eq, hy.value_eq, hz.value_eq]
      simp only [fieldX, fieldY, fieldZ]
      linear_combination ((conj b ^ 2 - 1) * (Real.sqrt ex * gx) * (cy.square - cz.square) +
        I * (1 + conj b ^ 2) * (Real.sqrt ey * gy) * (cz.square - cx.square) +
        (2 * conj b) * (Real.sqrt ez * gz) * (cx.square - cy.square)) * hcancel)
    simp only [re_ofReal_mul, add_re] at h ⊢
    linear_combination -h
  simp only [rowsReal, eal, eq1, hSeq]
  refine .cons (contains_mul hJ (contains_square hF)) (.cons (contains_mul (contains_mul hJ hF) hThird)
    (.cons (contains_mul hS hThird) (.cons hal (.cons hSG (.cons (contains_mul hS hF)
      (.cons (contains_mul (contains_mul hJ hU) hThird) (.cons ?_ (.cons hq1 .nil))))))))
  convert hru using 1
  ring

/-! ### The node theorem -/

open KYNativeZDerivativeChartTrace (alphaReal sgReal ru2Real q1Real)
open Bolza.Ac0060KyNineIntegrands (fieldFactor)

theorem density_eq (c q t : ℝ) : 96 * KYNativeZArea.density c q t = density0 c q t /
    (normSq (lowerEuler (branch q t ^ 4)) ^ 2 * (1 - normSq (disk c q t)) ^ 2) := by
  have h (w : ℂ) : ‖w‖ ^ 4 = normSq w ^ 2 := by rw [normSq_eq_norm_sq, ← pow_mul]
  have h' (w : ℂ) : Real.sqrt (normSq w) = ‖w‖ := by rw [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [KYNativeZArea.density, density0, h, h', ← normSq_eq_norm_sq, div_div, mul_div_assoc']
  congr 1 <;> ring

/-- The order of the rows is F2, m2, n2, alpha, SG, SF, U2, RU2, Q1. -/
def nodeValues (c q t : ℝ) : List ℝ :=
  let z := disk c q t
  let J := 96 * KYNativeZArea.density c q t
  let x := diskTrial (translate z) ^ 2
  let y := diskTrial (translate (turn z)) ^ 2
  let w := diskTrial z ^ 2
  let S := J * (2 * normSq (fieldFactor c q t) * (1 + normSq (branch q t)) ^ 2)
  [J * (x + y + w) ^ 2, J * (x + y + w) * (1 / 3), S * (1 / 3), alphaReal J z (branch q t) (fieldFactor c q t),
    sgReal J z (branch q t) (fieldFactor c q t), S * (x + y + w), J * ((y - w) ^ 2 + (w - x) ^ 2 + (x - y) ^ 2) * (1 / 3),
    ru2Real J z, q1Real J z (branch q t) (fieldFactor c q t)]

theorem fieldFactor_real {c q t : ℝ} (hc : 0 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    fieldFactor c q t = ((1 - normSq (disk c q t) : ℝ) : ℂ) ^ 2 * lowerEuler (branch q t ^ 4) ^ 4 := by
  have h := KYNativeZDerivativeField.fieldFactor_partner_real hc hq ht
  rw [KYNativeZDerivativeChart.fieldFactor_conj hc hq ht] at h
  have h' := congrArg conj h
  simpa only [conj_conj, map_mul, map_pow, conj_ofReal, ← normSq_eq_norm_sq] using h'

theorem half_contains (h₂ : SqrtChecked (point 2)) : (div sqrtTwo (point 2)).Contains (Real.sqrt 2 / 2) :=
  contains_div (contains_sqrt (nat_contains 2) h₂) (nat_contains 2) (by decide +kernel)

theorem half_eq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  rw [div_eq_div_iff two_ne_zero (Real.sqrt_pos.mpr two_pos).ne', one_mul, Real.mul_self_sqrt zero_le_two]

set_option maxHeartbeats 1000000 in
/-- **`nineBox` contains the nine integrands at every point of the box.** -/
theorem nineBox_contains {Q T C : Interval} {q t c : ℝ} (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hc₀ : 0 ≤ c) (hq01 : q ∈ Icc (0 : ℝ) 1) (ht01 : t ∈ Icc (0 : ℝ) 1) (five : fiveSide Q T C = true)
    (nine : nineSide Q T C = true) : List.Forall₂ Interval.Contains (nineBox Q T C) (nodeValues c q t) := by
  have hv := factors_sound hq ht hc hq01 ht01 five
  simp only [fiveSide, Bool.and_eq_true, and_assoc] at five
  obtain ⟨h₂, hU, -, -, -, -, -, -, -, -, -, -, -, hn₁, hn₂, -⟩ := five
  simp only [nineSide, Bool.and_eq_true, and_assoc] at nine
  obtain ⟨hχ, hp₁, hp₂, he₁, he₂, he₃, hs₁, hs₂, hs₃⟩ := nine
  obtain ⟨hS, hC, hV⟩ := constants_contain (of_sqrtOk h₂) (of_sqrtOk hU)
  have hh := half_contains (of_sqrtOk h₂)
  rw [nineBox_eq]
  generalize factors Q T C = v at *
  set z := disk c q t with hz
  have hz₁ : ‖z‖ < 1 := hv.disk_lt
  have hz₂ : ‖turn z‖ < 1 := (turn_norm z).trans_lt hz₁
  have hw : (sqrt chiBox).Contains (Real.sqrt (Real.sqrt 2 - 1)) := contains_sqrt hC (of_sqrtOk hχ)
  have hre : (turn z).re = (z.re + z.im) * (Real.sqrt 2 / 2) := by
    simp [turn, mul_re, mul_im]; ring
  have him : (turn z).im = (z.im - z.re) * (Real.sqrt 2 / 2) := by
    simp [turn, mul_re, mul_im]; ring
  have hPx := phase_contains hw hv.disk.1 hv.disk.2 (of_pos hp₁)
  have hPy := phase_contains (y := turn z) hw (by rw [hre]; exact contains_mul (Interval.contains_add hv.disk.1 hv.disk.2) hh)
    (by rw [him]; exact contains_mul (sub_contains hv.disk.2 hv.disk.1) hh) (of_pos hp₂)
  have hTurn : (⟨div sqrtTwo (point 2), (div sqrtTwo (point 2)).neg⟩ : ComplexBox).Contains (turn 1) := by
    refine ⟨?_, ?_⟩
    · convert hh using 1
      simp [turn, mul_re, mul_im]
    · convert Interval.contains_neg hh using 1
      simp [turn, mul_re, mul_im]
  have hK : diskToKlein (turn z) = _ := (KYNativeZMassRealGeometry.turned_klein z).2
  have hKx : (mul (v.kleinX.add v.kleinY) (div sqrtTwo (point 2))).Contains (diskToKlein (turn z)).1 := by
    rw [hK]
    simpa only [half_eq, ← div_eq_mul_one_div] using contains_mul (Interval.contains_add hv.kleinX hv.kleinY) hh
  have hKy : (mul (KYNativeZNineBox.sub v.kleinY v.kleinX) (div sqrtTwo (point 2))).Contains (diskToKlein (turn z)).2 := by
    rw [hK]
    simpa only [half_eq, ← div_eq_mul_one_div] using contains_mul (sub_contains hv.kleinY hv.kleinX) hh
  have hTd : defect (turn z) = defect z := by simp only [defect, normSq_eq_norm_sq, turn_norm]
  have hX := translated_contains hz₁ hS hC hV hv.kleinX hv.kleinY hv.root hPx (of_pos hn₁) (of_pos he₁)
  have hY := translated_contains hz₂ hS hC hV hKx hKy (by rw [hTd]; exact hv.root) (ComplexBox.contains_mul hPy hTurn)
    (of_pos hn₂) (of_pos he₂)
  have hZ := columnReal_contains hS hv.kleinX hv.kleinY hv.root (of_pos he₃)
  have eY : (columnY z (conj z)).phase = (1 - ((Real.sqrt (Real.sqrt 2 - 1) : ℝ) : ℂ) * conj (turn z)) /
      (1 - ((Real.sqrt (Real.sqrt 2 - 1) : ℝ) : ℂ) * turn z) * turn 1 := by
    simp only [columnY, translatePhase, shiftV, turn_partner]
    ring
  have sX := sound_of_trace (B := boxX v) (traceX hz₁) hX.1 hX.2.1 hX.2.2
  have sY := sound_of_trace (B := boxY v) (traceY hz₁) hY.1 hY.2.1 (by rw [eY]; exact hY.2.2)
  have sZ := sound_of_trace (B := boxZ v) (traceZ hz₁) hZ.2.2 hZ.1 (by simpa only [columnZ, mul_one] using (show (boxZ v).g.Contains _ from hZ.2.1))
  have hr : 0 < 1 - normSq z := by
    rw [normSq_eq_norm_sq]; exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz₁ two_ne_zero)
  have h := rowsBox_contains sX sY sZ (of_sqrtOk hs₁) (of_sqrtOk hs₂) (of_sqrtOk hs₃) hv.z hv.h hv.euler_pos hr hv.density0
    hv.density hv.fieldDensity
  rw [← fieldFactor_real hc₀ hq01 ht01, ← density_eq, valueX hz₁, valueY hz₁, valueZ hz₁, squareX hz₁, squareY hz₁,
    squareZ hz₁] at h
  exact h

end Bolza.KYBall.KYNativeZNineRowsSound

#print axioms Bolza.KYBall.KYNativeZNineRowsSound.polynomial_real
#print axioms Bolza.KYBall.KYNativeZNineRowsSound.trial_formulas
#print axioms Bolza.KYBall.KYNativeZNineRowsSound.translated_contains
#print axioms Bolza.KYBall.KYNativeZNineRowsSound.factors_sound
#print axioms Bolza.KYBall.KYNativeZNineRowsSound.rowsBox_contains
#print axioms Bolza.KYBall.KYNativeZNineRowsSound.nineBox_contains
