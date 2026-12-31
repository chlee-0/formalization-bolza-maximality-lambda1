/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Ball
import Bolza.PaperSkeleton.IntegratedChart.TrialRows
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Integer enclosures for the trigonometric values and jets in the
physical trial node tables. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open private P Q T from Bolza.PaperSkeleton.IntegratedChart.TrialRows
open Ba (one_in i_in add_in sub_in mul_in dv_in sc_in step)

/-! ## `cos` and `sin` -/

def horC (x : Ba) : Nat → Ba → Ba → (Ba → Ba → Bool) → Bool
  | 0, a, b, c => c a b
  | k + 1, a, b, c => fB ((Ba.i 1).sub ((x.mul b).dv (k + 1))) fun a' => fB ((x.mul a).dv (k + 1)) fun b' => horC x k a' b' c
/-- `cos x`, `sin x` for `|x| ≤ 2` -/
def Ba.cs (x : Ba) (c : Ba → Ba → Bool) : Bool :=
  bif Nat.ble (x.n.natAbs + x.e) (2 * N80) then horC x 31 (Ba.i 1) (Ba.i 0) fun a b => fB ⟨a.n, a.e + 1⟩ fun a => fB ⟨b.n, b.e + 1⟩ fun b => c a b else false

noncomputable def exC (k : ℕ) (z : ℂ) : ℂ := ∑ m ∈ Finset.range k, z ^ m / m.factorial

theorem horC_ok {x : Ba} {t : ℝ} (hx : x.In t) (k : ℕ) {a b : Ba} {A B : ℝ} (ha : a.In A) (hb : b.In B) {c : Ba → Ba → Bool} (hc : horC x k a b c = true) :
    ∃ a' b', a'.In (exC k (t * Complex.I) + (t * Complex.I) ^ k / k.factorial * (A + B * Complex.I)).re ∧ b'.In (exC k (t * Complex.I) + (t * Complex.I) ^ k / k.factorial * (A + B * Complex.I)).im ∧ c a' b' = true := by
  induction k generalizing a b A B with
  | zero => exact ⟨a, b, ha.cg (by simp [exC]), hb.cg (by simp [exC]), hc⟩
  | succ k ih =>
    rw [horC] at hc
    obtain ⟨a', h1, hc⟩ := step (sub_in one_in (dv_in (mul_in hx hb) k.succ_pos)) hc
    obtain ⟨b', h2, hc⟩ := step (dv_in (mul_in hx ha) k.succ_pos) hc
    obtain ⟨p, q, h3, h4, hc⟩ := ih h1 h2 hc
    have e : exC k (t * Complex.I) + (t * Complex.I) ^ k / k.factorial * (((1 - t * B / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) + ((t * A / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        exC (k + 1) (t * Complex.I) + (t * Complex.I) ^ (k + 1) / (k + 1).factorial * (A + B * Complex.I) := by
      have f : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have g : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have z : ((t : ℂ) * Complex.I) * (A + B * Complex.I) = t * A * Complex.I - t * B := by linear_combination ((t : ℂ) * B) * Complex.I_sq
      have r : ((t : ℂ) * Complex.I) ^ (k + 1) / (((k : ℂ) + 1) * (k.factorial : ℕ)) * (A + B * Complex.I) = ((t : ℂ) * Complex.I) ^ k / (k.factorial : ℕ) * (((t : ℂ) * Complex.I) * (A + B * Complex.I) / ((k : ℂ) + 1)) := by
        rw [pow_succ]; field_simp
      rw [exC, exC, Finset.sum_range_succ, Nat.factorial_succ]; push_cast
      rw [r, z]; ring
    exact ⟨p, q, h3.cg (by rw [e]), h4.cg (by rw [e]), hc⟩

theorem wide {a : Ba} {x y : ℝ} (h : a.In x) (e : |y - x| ≤ 1 / 2 ^ 80) : (⟨a.n, a.e + 1⟩ : Ba).In y := by
  simp only [Ba.In] at h ⊢; push_cast
  rw [show (2 : ℝ) ^ 80 * y - a.n = 2 ^ 80 * (y - x) + (2 ^ 80 * x - a.n) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)]
  have := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 2 ^ 80); rw [mul_one_div_cancel (by positivity)] at this; linarith

theorem cs_ok {x : Ba} {t : ℝ} (hx : x.In t) {c : Ba → Ba → Bool} (hc : x.cs c = true) : ∃ a b, a.In (Real.cos t) ∧ b.In (Real.sin t) ∧ c a b = true := by
  rw [Ba.cs] at hc; cases l : Nat.ble (x.n.natAbs + x.e) (2 * N80) with
  | false => rw [l] at hc; simp at hc
  | true =>
    rw [l, Bool.cond_true] at hc; have l : x.n.natAbs + x.e ≤ 2 * N80 := by simpa using l
    have x1 : |t| ≤ 2 := by
      have l : ((x.n.natAbs : ℕ) : ℝ) + x.e ≤ 2 * N80 := by exact_mod_cast l
      rw [nabs, N80_eq] at l
      have := abs_add_le (2 ^ 80 * t - (x.n : ℝ)) (x.n : ℝ); simp only [Ba.In] at hx; rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at this
      have : (2 : ℝ) ^ 80 * |t| ≤ 2 ^ 80 * 2 := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    obtain ⟨a, b, ha, hb, hc⟩ := horC_ok hx 31 one_in (i_in 0) hc
    simp only [fB_eq] at hc
    have e : exC 31 (t * Complex.I) + (t * Complex.I) ^ 31 / (Nat.factorial 31 : ℕ) * (((1 : ℝ) : ℂ) + (((0 : ℤ) : ℝ) : ℂ) * Complex.I) = exC 32 (t * Complex.I) := by
      rw [exC, exC, Finset.sum_range_succ _ 31]; push_cast; ring
    rw [e] at ha hb
    have nz : ‖(t : ℂ) * Complex.I‖ = |t| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have r : ‖Complex.exp (t * Complex.I) - exC 32 (t * Complex.I)‖ ≤ 1 / 2 ^ 80 := by
      refine (Complex.exp_bound' (n := 32) (by rw [nz, div_le_iff₀ (by positivity)]; push_cast; linarith)).trans ?_
      rw [nz]; have p : |t| ^ 32 ≤ 2 ^ 32 := pow_le_pow_left₀ (abs_nonneg _) x1 32
      have : |t| ^ 32 / (Nat.factorial 32 : ℕ) * 2 ≤ 2 ^ 32 / (Nat.factorial 32 : ℕ) * 2 := by gcongr
      exact this.trans (by norm_num [Nat.factorial])
    have r1 := (Complex.abs_re_le_norm _).trans r; have r2 := (Complex.abs_im_le_norm _).trans r
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at r1; rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at r2
    exact ⟨_, _, wide ha r1, wide hb r2, hc⟩

/-- `π` with the bounds of Mathlib (20 digits) -/
def piB : Ba := ⟨3797952473636338580790842, 6200⟩
theorem pi_in : piB.In Real.pi := by
  have a := Real.pi_gt_d20; have b := Real.pi_lt_d20
  simp only [Ba.In, piB]; rw [abs_le]; push_cast; norm_num at a b ⊢; constructor <;> linarith

/-! ## Jets: a value and the derivatives along two vectors -/

abbrev Pl := ℝ × ℝ
structure Jb where
  (f x y : Ba)
def fJ (j : Jb) (c : Jb → Bool) : Bool := fB j.f fun f => fB j.x fun x => fB j.y fun y => c ⟨f, x, y⟩
namespace Jb
def add (a b : Jb) : Jb := ⟨a.f.add b.f, a.x.add b.x, a.y.add b.y⟩
def sub (a b : Jb) : Jb := ⟨a.f.sub b.f, a.x.sub b.x, a.y.sub b.y⟩
def sc (z : Int) (a : Jb) : Jb := ⟨a.f.sc z, a.x.sc z, a.y.sc z⟩
def dv (a : Jb) (k : Nat) : Jb := ⟨a.f.dv k, a.x.dv k, a.y.dv k⟩
def sm (k : Ba) (a : Jb) : Jb := ⟨k.mul a.f, k.mul a.x, k.mul a.y⟩
def ac (k : Ba) (a : Jb) : Jb := ⟨a.f.add k, a.x, a.y⟩
def mul (a b : Jb) : Jb := ⟨a.f.mul b.f, (a.f.mul b.x).add (b.f.mul a.x), (a.f.mul b.y).add (b.f.mul a.y)⟩
/-- `j` encloses the value of `U` at `p` and its derivatives along `A` and `B` -/
def Ok (j : Jb) (p A B : Pl) (U : Pl → ℝ) : Prop := ∃ L : Pl →L[ℝ] ℝ, HasFDerivAt U L p ∧ j.f.In (U p) ∧ j.x.In (L A) ∧ j.y.In (L B)
variable {a b j : Jb} {p A B : Pl} {U V : Pl → ℝ}
theorem stepJ (h : j.Ok p A B U) {c : Jb → Bool} (hc : fJ j c = true) : ∃ j : Jb, j.Ok p A B U ∧ c j = true := ⟨j, h, by simpa only [fJ, fB_eq] using hc⟩
theorem Ok.cg (h : j.Ok p A B U) (e : ∀ q, U q = V q) : j.Ok p A B V := (funext e : U = V) ▸ h
theorem addJ (h : a.Ok p A B U) (h' : b.Ok p A B V) : (a.add b).Ok p A B fun q => U q + V q := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; obtain ⟨M, d', g1, g2, g3⟩ := h'; exact ⟨L + M, d.add d', add_in h1 g1, add_in h2 g2, add_in h3 g3⟩
theorem subJ (h : a.Ok p A B U) (h' : b.Ok p A B V) : (a.sub b).Ok p A B fun q => U q - V q := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; obtain ⟨M, d', g1, g2, g3⟩ := h'; exact ⟨L - M, d.sub d', sub_in h1 g1, sub_in h2 g2, sub_in h3 g3⟩
theorem smJ {k : Ba} {κ : ℝ} (hk : k.In κ) (h : a.Ok p A B U) : (a.sm k).Ok p A B fun q => κ * U q := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; exact ⟨κ • L, d.const_mul κ, mul_in hk h1, mul_in hk h2, mul_in hk h3⟩
theorem scJ (z : ℤ) (h : a.Ok p A B U) : (a.sc z).Ok p A B fun q => z * U q := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; exact ⟨(z : ℝ) • L, d.const_mul (z : ℝ), sc_in z h1, sc_in z h2, sc_in z h3⟩
theorem dvJ {k : ℕ} (hk : 0 < k) (h : a.Ok p A B U) : (a.dv k).Ok p A B fun q => U q / k := by
  obtain ⟨L, d, h1, h2, h3⟩ := h
  have e (z : ℝ) : z / k = (1 / (k : ℝ)) * z := by ring
  have h : (a.dv k).Ok p A B fun q => (1 / (k : ℝ)) * U q := ⟨(1 / (k : ℝ)) • L, d.const_mul (1 / (k : ℝ)), (dv_in h1 hk).cg (e _), (dv_in h2 hk).cg (e _), (dv_in h3 hk).cg (e _)⟩
  exact h.cg fun q => (e _).symm
theorem acJ {k : Ba} {κ : ℝ} (hk : k.In κ) (h : a.Ok p A B U) : (a.ac k).Ok p A B fun q => U q + κ := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; exact ⟨L, d.add_const κ, add_in h1 hk, h2, h3⟩
theorem mulJ (h : a.Ok p A B U) (h' : b.Ok p A B V) : (a.mul b).Ok p A B fun q => U q * V q := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; obtain ⟨M, d', g1, g2, g3⟩ := h'
  exact ⟨U p • M + V p • L, d.mul d', mul_in h1 g1, (add_in (mul_in h1 g2) (mul_in g1 h2)).cg rfl, (add_in (mul_in h1 g3) (mul_in g1 h3)).cg rfl⟩
end Jb
open Jb (stepJ addJ subJ smJ scJ dvJ acJ mulJ)

/-- `P`, `Q`, `T` of the point with the coordinates `x`, `y` -/
def pqt (x y : Jb) (c : Jb → Jb → Jb → Bool) : Bool :=
  fJ (x.mul x) fun x2 => fJ (y.mul y) fun y2 => fJ (y2.mul (y2.add (x2.sc 3))) fun q => fJ ((((y.sc (-4)).add (y2.sc 2)).add (q.sc 3)).dv 4) fun P =>
  fJ ((x.mul (((y.sc 6).add (x2.sc 8)).ac (Ba.i (-3)))).dv 4) fun Q => fJ (y.mul (x2.add y2)) fun w =>
  fJ (((((((y2.sc 2).sub y).sub x2).sub (w.sc 2)).ac (Ba.i 1)).sc 5).dv 16) fun T => c P Q T

section
variable {p A B : Pl}

theorem pqt_ok {x y : Jb} {X Y : Pl → ℝ} (hx : x.Ok p A B X) (hy : y.Ok p A B Y) {c : Jb → Jb → Jb → Bool} (hc : pqt x y c = true) :
    ∃ a b d : Jb, a.Ok p A B (fun q => P (X q, Y q)) ∧ b.Ok p A B (fun q => Q (X q, Y q)) ∧ d.Ok p A B (fun q => T (X q, Y q)) ∧ c a b d = true := by
  rw [pqt] at hc
  obtain ⟨x2, i1, hc⟩ := stepJ (mulJ hx hx) hc
  obtain ⟨y2, i2, hc⟩ := stepJ (mulJ hy hy) hc
  obtain ⟨q, i3, hc⟩ := stepJ (mulJ i2 (addJ i2 (scJ 3 i1))) hc
  obtain ⟨pBall, i4, hc⟩ := stepJ (dvJ (k := 4) (by norm_num) (addJ (addJ (scJ (-4) hy) (scJ 2 i2)) (scJ 3 i3))) hc
  obtain ⟨qBall, i5, hc⟩ := stepJ (dvJ (k := 4) (by norm_num) (mulJ hx (acJ (i_in (-3)) (addJ (scJ 6 hy) (scJ 8 i1))))) hc
  obtain ⟨w, i6, hc⟩ := stepJ (mulJ hy (addJ i1 i2)) hc
  obtain ⟨tBall, i7, hc⟩ := stepJ (dvJ (k := 16) (by norm_num) (scJ 5 (acJ one_in (subJ (subJ (subJ (scJ 2 i2) hy) i1) (scJ 2 i6))))) hc
  exact ⟨pBall, qBall, tBall, i4.cg fun q => by simp only [P]; push_cast; ring,
    i5.cg fun q => by
      change _ = X q * (3 * (2 * Y q - 1) + 8 * (X q) ^ 2) / 4
      push_cast
      ring,
    i7.cg fun q => by simp only [T]; push_cast; ring, hc⟩

end

/-- the jet of `TrialRows` in a triple of balls -/
def JI (b : Jb) (j : TrialRows.Jet) : Prop := b.f.In j.1 ∧ b.x.In j.2.1 ∧ b.y.In j.2.2
theorem JI.cg {b : Jb} {j k : TrialRows.Jet} (h : JI b j) (e : j = k) : JI b k := e ▸ h
theorem Jb.Ok.ji {j : Jb} {p A B : Pl} {U : Pl → ℝ} (h : j.Ok p A B U) : JI j (U p, fderiv ℝ U p A, fderiv ℝ U p B) := by
  obtain ⟨L, d, h1, h2, h3⟩ := h; rw [d.fderiv]; exact ⟨h1, h2, h3⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.cs_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.pi_in
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.pqt_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Jb.Ok.ji
