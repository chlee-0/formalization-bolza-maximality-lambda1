/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualIntegerMoments

/-! Integer recurrence for the angular rows through weighted degree 62.
The proof uses the angular functional's three recurrence laws. -/

namespace Bolza.KYBall.KleinResidualMomentRows

set_option autoImplicit false

open KleinOctagonSquare (chi)
open KleinResidualIntegerMoments (IntPair add scale mul eval eval_add eval_scale eval_mul)

private def chiPower : ℕ → IntPair
  | 0 => (1, 0)
  | k + 1 => mul (chiPower k) (3, -2)

private theorem eval_chiPower (k : ℕ) : eval (chiPower k) = (chi ^ 2) ^ k := by
  have hchi : eval (3, -2) = chi ^ 2 :=
    KleinResidualQuadraticMoments.eval_chiSq
  induction k with
  | zero => simp [chiPower, eval]
  | succ k ih => simpa only [chiPower, eval_mul, ih, hchi] using
      (pow_succ (chi ^ 2) k).symm

private def tabulate (f : ℕ → IntPair) : Array IntPair :=
  Array.ofFn (fun k : Fin 63 => f k.val)

private def get (r : Array IntPair) (k : ℕ) : IntPair :=
  if hk : k < r.size then r[k] else (0, 0)

private theorem get_tabulate (f : ℕ → IntPair) {k : ℕ} (hk : k ≤ 62) :
    get (tabulate f) k = f k := by
  have h : k < (tabulate f).size := by
    simpa [tabulate] using Nat.lt_succ_of_le hk
  rw [get, dif_pos h]
  simp [tabulate]

private def initial (L : ℕ) : Array IntPair :=
  tabulate fun k => scale ((L / (2 * k + 1) : ℕ) : ℤ) (chiPower k)

private def raiseJ (r : Array IntPair) : Array IntPair :=
  tabulate fun k => add (add (get r (k + 1)) (scale (-2) (get r (k + 2)))) (get r (k + 3))

private def raiseI (r : Array IntPair) : Array IntPair :=
  tabulate fun k => add (get r k) (get r (k + 1))

private def rowJ (L : ℕ) : ℕ → Array IntPair
  | 0 => initial L
  | j + 1 => raiseJ (rowJ L j)

def row (L j : ℕ) : ℕ → Array IntPair
  | 0 => rowJ L j
  | i + 1 => raiseI (row L j i)

private theorem eval_initial (L k : ℕ) (hk : k ≤ 62) (hd : 2 * k + 1 ∣ L) :
    eval (get (initial L) k) = (L : ℝ) * ((chi ^ 2) ^ k / (2 * (k : ℝ) + 1)) := by
  rw [initial, get_tabulate _ hk, eval_scale, eval_chiPower, Int.cast_natCast]
  have hm : ((L / (2 * k + 1) : ℕ) : ℝ) * (2 * (k : ℝ) + 1) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have he : ((L / (2 * k + 1) : ℕ) : ℝ) = (L : ℝ) / (2 * (k : ℝ) + 1) :=
    (eq_div_iff (by positivity)).mpr hm
  rw [he]
  ring

/-- The integer recurrence computes the angular functional at the same
scale throughout the triangular index range used in the trial. -/
theorem eval_row (L : ℕ) (hd : ∀ k ≤ 62, 2 * k + 1 ∣ L)
    (F : ℕ → ℕ → ℕ → ℝ)
    (hbase : ∀ k, F 0 0 k = (chi ^ 2) ^ k / (2 * (k : ℝ) + 1))
    (hJ : ∀ j k, F 0 (j + 1) k = F 0 j (k + 1) - 2 * F 0 j (k + 2) + F 0 j (k + 3))
    (hI : ∀ i j k, F (i + 1) j k = F i j k + F i j (k + 1))
    (i j k : ℕ) (hk : i + 4 * j + k ≤ 62) :
    eval (get (row L j i) k) = (L : ℝ) * F i j k := by
  have hrowJ (j k : ℕ) (h : 4 * j + k ≤ 62) :
      eval (get (rowJ L j) k) = (L : ℝ) * F 0 j k := by
    induction j generalizing k with
    | zero =>
      rw [rowJ, hbase, eval_initial L k (by omega) (hd k (by omega))]
    | succ j ih =>
      rw [rowJ, raiseJ, get_tabulate _ (by omega), eval_add, eval_add, eval_scale,
        ih (k + 1) (by omega), ih (k + 2) (by omega), ih (k + 3) (by omega), hJ]
      push_cast
      ring
  induction i generalizing k with
  | zero => exact hrowJ j k (by omega)
  | succ i ih =>
    rw [row, raiseI, get_tabulate _ (by omega), eval_add, ih k (by omega),
      ih (k + 1) (by omega), hI, mul_add]

/-- Apply the radial denominator with a second integer scale. -/
def moment (L K i j : ℕ) : IntPair :=
  scale ((K / (i + 4 * j + 1) : ℕ) : ℤ) (get (row L j i) 0)

theorem eval_moment (L K i j : ℕ) (hK : i + 4 * j + 1 ∣ K)
    (F : ℝ) (h : eval (get (row L j i) 0) = (L : ℝ) * F) :
    eval (moment L K i j) = ((2 * L * K : ℕ) : ℝ) * (F / (2 * (i : ℝ) + 8 * j + 2)) := by
  have hm : ((K / (i + 4 * j + 1) : ℕ) : ℝ) * ((i : ℝ) + 4 * j + 1) = (K : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hK
  rw [moment, eval_scale, h, Int.cast_natCast]
  have he : ((K / (i + 4 * j + 1) : ℕ) : ℝ) = (K : ℝ) / ((i : ℝ) + 4 * j + 1) :=
    (eq_div_iff (by positivity)).mpr hm
  rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hden : 2 * (i : ℝ) + 8 * j + 2 = 2 * ((i : ℝ) + 4 * j + 1) := by ring
  rw [hden]
  field_simp <;> ring

private def entries (K j : ℕ) : ℕ → ℕ → Array IntPair → List IntPair
  | 0, _, _ => []
  | n + 1, i, r =>
    scale ((K / (i + 4 * j + 1) : ℕ) : ℤ) (get r 0) ::
      entries K j n (i + 1) (raiseI r)

/-- Compute all needed entries of one angular-power row in a single pass. -/
def momentRow (L K j : ℕ) : List IntPair :=
  entries K j (63 - 4 * j) 0 (row L j 0)

private theorem entries_get (L K j n i k : ℕ) (hk : k < n) :
    ((entries K j n i (row L j i))[k]?).getD (0, 0) = moment L K (i + k) j := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [entries, moment]
    | succ k =>
      change ((entries K j n (i + 1) (row L j (i + 1)))[k]?).getD (0, 0) =
        moment L K (i + (k + 1)) j
      rw [ih (i + 1) k (by omega)]
      congr 1
      omega

theorem momentRow_get (L K i j : ℕ) (h : i + 4 * j ≤ 62) :
    ((momentRow L K j)[i]?).getD (0, 0) = moment L K i j := by
  simpa only [momentRow, zero_add] using
    entries_get L K j (63 - 4 * j) 0 i (by omega)

end Bolza.KYBall.KleinResidualMomentRows

#print axioms Bolza.KYBall.KleinResidualMomentRows.eval_row
#print axioms Bolza.KYBall.KleinResidualMomentRows.eval_moment
#print axioms Bolza.KYBall.KleinResidualMomentRows.momentRow_get
