/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPositiveLift
import Mathlib.Tactic

/-! Half-turn trace and separating test for three developed folds. -/

set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped UpperHalfPlane MatrixGroups

namespace Bolza.PaperSkeleton.KYGlobal.FoldWord

/-- The half-turn about a point of the upper half-plane, as a matrix of determinant one. -/
def turn (p : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.re / p.im, -(p.re ^ 2 + p.im ^ 2) / p.im; 1 / p.im, -p.re / p.im]

theorem turn_det (p : ℍ) : (turn p).det = 1 := by
  have h := p.im_pos.ne'
  rw [turn, det_fin_two_of]; field_simp; ring

theorem turn_sq (p : ℍ) : turn p * turn p = -1 := by
  have h := p.im_pos.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem cosh_dist (p q : ℍ) :
    cosh (dist p q) = ((p.re - q.re) ^ 2 + p.im ^ 2 + q.im ^ 2) / (2 * p.im * q.im) := by
  have hp := p.im_pos.ne'
  have hq := q.im_pos.ne'
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp; ring

/-- The Gram determinant of three points of the hyperboloid, from the three distances. -/
def gram (x y z : ℝ) : ℝ := 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2

/-- The square of the trace of the product of three half-turns. -/
theorem trace_three_sq (p q r : ℍ) :
    (turn p * turn q * turn r).trace ^ 2 = 4 * gram (cosh (dist p q)) (cosh (dist q r)) (cosh (dist p r)) := by
  have hp := p.im_pos.ne'
  have hq := q.im_pos.ne'
  have hr := r.im_pos.ne'
  rw [cosh_dist, cosh_dist, cosh_dist, gram]
  simp only [turn, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  field_simp; ring

/-- The commutator of the two periods is minus the square of the product of three half-turns. -/
theorem commutator_eq (o a b : ℍ) :
    turn b * turn o * (turn a * turn o) * (turn o * turn b) * (turn o * turn a) = -(turn b * turn o * turn a) ^ 2 := by
  have h : turn b * turn o * (turn a * turn o) * (turn o * turn b) * (turn o * turn a) =
      turn b * turn o * turn a * (turn o * turn o) * turn b * turn o * turn a := by simp only [Matrix.mul_assoc]
  rw [h, turn_sq, pow_two]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem commutator_trace (o a b : ℍ) :
    (turn b * turn o * (turn a * turn o) * (turn o * turn b) * (turn o * turn a)).trace =
      2 - 4 * gram (cosh (dist b o)) (cosh (dist o a)) (cosh (dist b a)) := by
  rw [commutator_eq, ← trace_three_sq]
  have hd : (turn b * turn o * turn a).det = 1 := by simp [det_mul, turn_det]
  generalize turn b * turn o * turn a = N at hd ⊢
  rw [det_fin_two] at hd
  simp only [pow_two, trace_neg, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination 2 * hd

/-- **Length of the separating geodesic.** Its class is the commutator, so the absolute trace is `2 cosh (L/2)`. -/
theorem cosh_quarter_sq {o a b : ℍ} {L : ℝ} (hL : 0 < L)
    (htr : |(turn b * turn o * (turn a * turn o) * (turn o * turn b) * (turn o * turn a)).trace| = 2 * cosh (L / 2)) :
    cosh (L / 4) ^ 2 = gram (cosh (dist b o)) (cosh (dist o a)) (cosh (dist b a)) := by
  have h1 : 1 < cosh (L / 2) := one_lt_cosh.mpr (by positivity)
  have hG : 0 ≤ 4 * gram (cosh (dist b o)) (cosh (dist o a)) (cosh (dist b a)) := by
    rw [← trace_three_sq]; positivity
  rw [commutator_trace] at htr
  have h2 : cosh (L / 2) = 2 * cosh (L / 4) ^ 2 - 1 := by
    rw [show L / 2 = 2 * (L / 4) by ring, cosh_two_mul, sinh_sq]; ring
  rcases abs_cases (2 - 4 * gram (cosh (dist b o)) (cosh (dist o a)) (cosh (dist b a))) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] at htr <;> linarith

/-- The number `D` of the text. -/
def disc (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z - 1

/-- Two folds on cuff `j` at the offsets `r`, `r'`, one fold on cuff `i` at the offset `q`, with the dual
seam formula. The Gram determinant depends on the offset `q` only. -/
theorem gram_folds {ci cj ck si sj C q r r' : ℝ} (hsi : si ≠ 0) (hsj : sj ≠ 0) (hi : si ^ 2 = ci ^ 2 - 1)
    (hj : sj ^ 2 = cj ^ 2 - 1) (hC : C = (ck + ci * cj) / (si * sj)) (hr : cosh (r - r') = cj) :
    gram cj (C * cosh q * cosh r + sinh q * sinh r) (C * cosh q * cosh r' + sinh q * sinh r') * si ^ 2 =
      disc ci cj ck * cosh q ^ 2 := by
  have h2 := cosh_sq r'
  have h3 := cosh_sq q
  have hc : cosh r = cj * cosh r' + sinh (r - r') * sinh r' := by
    have h := cosh_add (r - r') r'
    rwa [sub_add_cancel, hr] at h
  have hs : sinh r = sinh (r - r') * cosh r' + cj * sinh r' := by
    have h := sinh_add (r - r') r'
    rwa [sub_add_cancel, hr] at h
  have hk : sinh (r - r') ^ 2 = cj ^ 2 - 1 := by rw [sinh_sq, hr]
  have key : gram cj (C * cosh q * cosh r + sinh q * sinh r) (C * cosh q * cosh r' + sinh q * sinh r') =
      sj ^ 2 * ((C ^ 2 - 1) * cosh q ^ 2) := by
    rw [hc, hs, hj, gram]
    generalize sinh (r - r') = k at hk ⊢
    linear_combination (-(C * cosh q * sinh r' + sinh q * cosh r') ^ 2) * hk +
      (cj ^ 2 - 1) * ((C * cosh q) ^ 2 - sinh q ^ 2) * h2 + (cj ^ 2 - 1) * h3
  have hN : C * (si * sj) = ck + ci * cj := by rw [hC]; field_simp
  rw [key, disc]
  linear_combination (cosh q ^ 2) * (C * (si * sj) + (ck + ci * cj)) * hN - (cosh q ^ 2) * (sj ^ 2 * hi + (ci ^ 2 - 1) * hj)

/-- **The separating test of the shortest-matching route** (`sepTest` of main, with `q = a_i u_i`), from the
three folds `O`, `B` on cuff `j` and `A` on cuff `i`, and a separating geodesic longer than `7.537`. -/
theorem sepTest_of_word {ci cj ck si sj q r r' L : ℝ} {o a b : ℍ} (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hi : si ^ 2 = ci ^ 2 - 1) (hj : sj ^ 2 = cj ^ 2 - 1) (hr : cosh (r - r') = cj)
    (hbo : cosh (dist b o) = cj)
    (hoa : cosh (dist o a) = (ck + ci * cj) / (si * sj) * cosh q * cosh r + sinh q * sinh r)
    (hba : cosh (dist b a) = (ck + ci * cj) / (si * sj) * cosh q * cosh r' + sinh q * sinh r')
    (htr : |(turn b * turn o * (turn a * turn o) * (turn o * turn b) * (turn o * turn a)).trace| = 2 * cosh (L / 2))
    (hL : 7537 / 1000 < L) :
    cosh ((7537 / 1000 : ℝ) / 4) ^ 2 * si ^ 2 < disc ci cj ck * cosh q ^ 2 := by
  have hq := cosh_quarter_sq (by linarith) htr
  rw [hbo, hoa, hba] at hq
  rw [← gram_folds hsi hsj hi hj rfl hr, ← hq]
  have h1 : cosh ((7537 / 1000 : ℝ) / 4) < cosh (L / 4) := by
    rw [cosh_lt_cosh, abs_of_pos (by norm_num), abs_of_pos (by linarith)]; linarith
  have h2 : cosh ((7537 / 1000 : ℝ) / 4) ^ 2 < cosh (L / 4) ^ 2 := pow_lt_pow_left₀ h1 (cosh_pos _).le two_ne_zero
  exact mul_lt_mul_of_pos_right h2 (by positivity)

open ThinPartUniformizingAction (nativeSL2 nativeSL2_neg)
open BersDraft.Hyperelliptic (Hyperelliptic)
open BersDraft.HyperellipticQuotientBranchChart (BranchChart)
open BersDraft.HyperellipticQuotientTurnMatrix (centerTurn)
open BersDraft.HyperellipticQuotientPositiveLift (turn_eq_native_conjugate)

/-- The determinant-one matrix of the half-turn, with the sign used in
the commutator trace formula. -/
def turnSL (p : ℍ) : SL(2, ℝ) := ⟨turn p, turn_det p⟩

theorem turn_eq_nativeSL {X : Model.GenusTwo} {h : Hyperelliptic X} {p : ℍ}
    (P : BranchChart h p) : P.turn = nativeSL2 (turnSL p) := by
  have hm : nativeSL2 p.toSL2R UpperHalfPlane.I = p := UpperHalfPlane.toSL2R_smul_I p
  have hmat : turnSL p = -(p.toSL2R * centerTurn * p.toSL2R⁻¹) := by
    let r := sqrt p.im
    have hr : sqrt p.im = r := rfl
    have hs : r ^ 2 = p.im := sq_sqrt p.im_pos.le
    have hn : r ≠ 0 := (sqrt_pos.2 p.im_pos).ne'
    apply Subtype.ext
    change turn p = -((p.toSL2R : Matrix (Fin 2) (Fin 2) ℝ) *
      !![0, 1; -1, 0] * ((p.toSL2R⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, Matrix.SpecialLinearGroup.SL2_inv_expl, UpperHalfPlane.coe_toSL2R,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr] <;>
      rw [← hs] <;> field_simp [hn] <;> ring
  rw [hmat, nativeSL2_neg]
  exact turn_eq_native_conjugate P p.toSL2R hm

/-- The matrix used by the trace computation lifts the commutator
of the two actual branch-turn periods. -/
def wordSL (o a b : ℍ) : SL(2, ℝ) :=
  turnSL b * turnSL o * (turnSL a * turnSL o) * (turnSL o * turnSL b) * (turnSL o * turnSL a)

private theorem turn_inverse_period (p q : ℍ) :
    (turnSL p * turnSL q)⁻¹ = turnSL q * turnSL p := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change turn q * turn p * (turn p * turn q) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (turn p), turn_sq]
  simp [turn_sq]

theorem word_native {X : Model.GenusTwo} {h : Hyperelliptic X} {o a b : ℍ}
    (O : BranchChart h o) (A : BranchChart h a) (B : BranchChart h b) :
    nativeSL2 (wordSL o a b) =
      B.turn * O.turn * (A.turn * O.turn) * (B.turn * O.turn)⁻¹ * (A.turn * O.turn)⁻¹ := by
  rw [wordSL, ← turn_inverse_period b o, ← turn_inverse_period a o]
  simp only [map_mul, map_inv, ← turn_eq_nativeSL O, ← turn_eq_nativeSL A, ← turn_eq_nativeSL B]

end Bolza.PaperSkeleton.KYGlobal.FoldWord

#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.turn_det
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.trace_three_sq
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.commutator_trace
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.cosh_quarter_sq
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.gram_folds
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.sepTest_of_word
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.turn_eq_nativeSL
#print axioms Bolza.PaperSkeleton.KYGlobal.FoldWord.word_native
