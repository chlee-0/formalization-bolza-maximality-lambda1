/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rounding
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Block
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedEngine
/-! Node majorants of degree two for the trial rows: soundness of the program `KYTrialEngine`. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model (Nm Nf maj_ok)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rounding (near_dv wgt_ok wgl_ok pr_ok pr2_ok)
variable {ξ : Fin 3 → ℝ}

/-! ## Series of degree four -/

theorem inv4_ok (hξ : ∀ i, |ξ i| ≤ 1) {e : ℕ} (he : e ≤ 511) {f : ℝ} {p : Mo} (h : Sem ξ (2 ^ e) p f) (hl : p.a.length = 5) {c : Mo → Bool} (hc : inv4 e p c = true) :
    ∃ q, c q = true ∧ Sem ξ (2 ^ 200) q (1 / f) ∧ q.a.length = 5 ∧ 0 < f := by
  rw [inv4, fN_eq] at hc
  generalize 2 ^ (e + 40) / (hd p.a).toNat = q at hc
  by_cases hq : q = 0
  · subst hq; exact absurd hc (by simp)
  rw [beq0 hq, Bool.cond_false, fZs_eq, fNs_eq] at hc
  have q0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have E : (2 : ℝ) ^ e ≠ 0 := by positivity
  obtain ⟨r, a, b, d, w⟩ := ser_ok hξ he h (by simp [hl]) (u := (2 ^ 40) ^ 5 / q) (g := 1 / f) hc fun z Q hz hQ k => by
    rw [mul_div_assoc, div_self E, mul_one, s_eq] at k
    rw [s_eq] at hQ ⊢
    rw [show ((2 : ℝ) ^ 40) ^ 5 / q * (1 / f) = (2 ^ 40) ^ 5 / (2 ^ 40 + z) by rw [← k, div_mul_div_comm, mul_one], Nat.cast_one]
    refine inv_real 5 hz hQ (.inr ?_)
    simp only [poly]; push_cast; ring
  refine ⟨r, a, b.cg ?_, by rw [d, hl], ?_⟩
  · rw [mul_div_cancel₀ _ q0.ne', ← pow_mul]
  · rw [mul_div_assoc, div_self E, mul_one] at w; exact pos_of_mul_pos_right w q0.le

/-- square root series, degree four -/
theorem root4 {t : ℝ} (h0 : 0 < t) (h : |t ^ 2 - 1| < 1) : |128 / t - (128 - 64 * (t ^ 2 - 1) + 48 * (t ^ 2 - 1) ^ 2 - 40 * (t ^ 2 - 1) ^ 3 + 35 * (t ^ 2 - 1) ^ 4)| ≤ 32 * (|t ^ 2 - 1| ^ 5 / (1 - |t ^ 2 - 1|)) := by
  have e : 128 / t - (128 - 64 * (t ^ 2 - 1) + 48 * (t ^ 2 - 1) ^ 2 - 40 * (t ^ 2 - 1) ^ 3 + 35 * (t ^ 2 - 1) ^ 4) = -((t - 1) ^ 5 * (35 * t ^ 4 + 175 * t ^ 3 + 345 * t ^ 2 + 325 * t + 128) / t) := by field_simp; ring
  have p : 0 < 1 - |t ^ 2 - 1| := by linarith
  have R0 : 0 < 35 * t ^ 4 + 175 * t ^ 3 + 345 * t ^ 2 + 325 * t + 128 := by positivity
  have k : (35 * t ^ 4 + 175 * t ^ 3 + 345 * t ^ 2 + 325 * t + 128) * (1 - |t ^ 2 - 1|) ≤ 32 * (t + 1) ^ 5 * t := by
    rcases le_total t 1 with u | u
    · rw [abs_of_nonpos (by nlinarith)]
      have b2 : t ^ 2 ≤ t := pow_le_of_le_one h0.le u (by norm_num)
      have b3 : t ^ 3 ≤ t := pow_le_of_le_one h0.le u (by norm_num)
      have b4 : t ^ 4 ≤ t := pow_le_of_le_one h0.le u (by norm_num)
      have b5 : t ^ 5 ≤ t := pow_le_of_le_one h0.le u (by norm_num)
      have : 0 ≤ t * (32 + 32 * t - 5 * t ^ 2 - 25 * t ^ 3 - 15 * t ^ 4 - 3 * t ^ 5) := mul_nonneg h0.le (by linarith)
      linarith
    · have : 1 - |t ^ 2 - 1| ≤ 1 := by linarith [abs_nonneg (t ^ 2 - 1)]
      refine (mul_le_of_le_one_right R0.le this).trans ?_
      obtain ⟨x, rfl⟩ : ∃ x, t = 1 + x := ⟨t - 1, by ring⟩
      have x0 : 0 ≤ x := by linarith
      refine sub_nonneg.1 ?_
      ring_nf; positivity
  have f1 : |t ^ 2 - 1| ^ 5 = |t - 1| ^ 5 * (t + 1) ^ 5 := by rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, abs_mul, abs_of_pos (show 0 < t + 1 by linarith), mul_pow]
  rw [e, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos R0, abs_of_pos h0, ← mul_div_assoc, div_le_div_iff₀ h0 p, f1]
  calc _ = |t - 1| ^ 5 * ((35 * t ^ 4 + 175 * t ^ 3 + 345 * t ^ 2 + 325 * t + 128) * (1 - |t ^ 2 - 1|)) := by ring
    _ ≤ |t - 1| ^ 5 * (32 * (t + 1) ^ 5 * t) := by gcongr
    _ = _ := by ring

theorem isq4_ok (hξ : ∀ i, |ξ i| ≤ 1) {e : ℕ} (he : e + 40 ≤ 511) {f : ℝ} {p : Mo} (h : Sem ξ (2 ^ e) p f) (hl : p.a.length = 5) {c : Mo → Bool} (hc : isq4 e p c = true) :
    ∃ q, c q = true ∧ Sem ξ (2 ^ 207) q (1 / √f) ∧ q.a.length = 5 ∧ 0 < f := by
  rw [isq4, fN_eq] at hc
  obtain ⟨q, hc⟩ := newton_ok _ _ _ _ hc
  by_cases hq : q = 0
  · subst hq; exact absurd hc (by simp)
  rw [beq0 hq, Bool.cond_false, fN_eq, fZs_eq, fNs_eq] at hc
  have q0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have E : (2 : ℝ) ^ e ≠ 0 := by positivity
  have F : ((q * q : ℕ) : ℝ) * 2 ^ e / 2 ^ (e + 40) * f = q ^ 2 * f / 2 ^ 40 := by push_cast; rw [pow_add]; field_simp
  obtain ⟨r, a, b, d, w⟩ := ser_ok hξ he h (by simp [hl]) (u := 128 * (2 ^ 40) ^ 5 / q) (g := 1 / √f) hc fun z Q hz hQ k => by
    rw [F, s_eq] at k
    rw [s_eq] at hQ ⊢
    set S : ℝ := 2 ^ 40 with hS
    have S0 : 0 < S := by positivity
    have zS := abs_lt.1 (hz.trans_lt hQ)
    have fp : 0 < f := by
      have : 0 < q ^ 2 * f / S := by rw [k]; linarith
      by_contra n; rw [not_lt] at n
      have : q ^ 2 * f / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) n) S0.le
      linarith
    set t := q * √f / S with ht
    have t0 : 0 < t := by have := Real.sqrt_pos.2 fp; positivity
    have t2 : t ^ 2 - 1 = z / S := by
      rw [ht, div_pow, mul_pow, Real.sq_sqrt fp.le, eq_div_iff S0.ne', sub_mul, pow_two S, ← div_div, div_mul_cancel₀ _ S0.ne', k]; ring
    have az : |t ^ 2 - 1| = |z| / S := by rw [t2, abs_div, abs_of_pos S0]
    have t1 : |t ^ 2 - 1| < 1 := by rw [az, div_lt_one S0]; exact hz.trans_lt hQ
    have zt : z = S * (t ^ 2 - 1) := by rw [t2]; field_simp
    have pz : 0 < S - |z| := by linarith [hz.trans_lt hQ]
    have U : 128 * S ^ 5 / q * (1 / √f) = S ^ 4 * (128 / t) := by have := (Real.sqrt_pos.2 fp).ne'; rw [ht]; field_simp
    have P : poly [128 * 2 ^ 160, -64 * 2 ^ 120, 48 * 2 ^ 80, -40 * 2 ^ 40, 35] z = S ^ 4 * (128 - 64 * (t ^ 2 - 1) + 48 * (t ^ 2 - 1) ^ 2 - 40 * (t ^ 2 - 1) ^ 3 + 35 * (t ^ 2 - 1) ^ 4) := by
      rw [zt, hS]; simp only [poly]; push_cast; ring
    rw [U, P, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (root4 t0 t1) (by positivity)).trans ?_
    have := pow_mono 5 hz hQ
    rw [az, show S ^ 4 * (32 * ((|z| / S) ^ 5 / (1 - |z| / S))) = 32 * (|z| ^ 5 / (S - |z|)) by rw [show 1 - |z| / S = (S - |z|) / S by field_simp]; field_simp]
    simp only [List.length_cons, List.length_nil]; push_cast; rw [mul_div_assoc]; linarith
  refine ⟨r, a, b.cg ?_, by rw [d, hl], ?_⟩
  · rw [mul_div_cancel₀ _ q0.ne', ← pow_mul]; norm_num
  · rw [F] at w; by_contra n; rw [not_lt] at n
    have : (q : ℝ) ^ 2 * f / 2 ^ 40 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) n) (by positivity)
    linarith

theorem invn4_ok (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : M ξ 4 p f) {c : Mo → Bool} (hc : invn4 p c = true) : ∃ r, c r = true ∧ M ξ 4 r (1 / f) ∧ 0 < f := by
  obtain ⟨q, a, b, l, p⟩ := inv4_ok hξ (by norm_num) h.1 h.2 hc
  obtain ⟨r, a, b⟩ := nk_ok hξ (D := 4) (by norm_num) (b.cg (s' := 2 ^ (40 + 160)) (f' := 1 / f) (by norm_num)) l a
  exact ⟨r, a, b, p⟩
theorem isqn4_ok (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : M ξ 4 p f) {c : Mo → Bool} (hc : isqn4 p c = true) : ∃ r, c r = true ∧ M ξ 4 r (1 / √f) ∧ 0 < f := by
  obtain ⟨q, a, b, l, p⟩ := isq4_ok hξ (by norm_num) h.1 h.2 hc
  obtain ⟨r, a, b⟩ := nk_ok hξ (D := 4) (by norm_num) (b.cg (s' := 2 ^ (40 + 167)) (f' := 1 / √f) (by norm_num)) l a
  exact ⟨r, a, b, p⟩
theorem M.tr4 (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : M ξ 5 p f) : M ξ 4 (p.tr 5) f := ⟨h.1.tr hξ 5, by simp [Mo.tr, h.2]⟩

/-! ## Linear combinations -/

/-- models of degree four and their values -/
def M4 (ξ : Fin 3 → ℝ) (p : List Mo) (f : List ℝ) : Prop := List.Forall₂ (M ξ 4) p f
theorem z5_ok (S : ℝ) : Sem ξ S z5 0 ∧ z5.a.length = 5 :=
  ⟨⟨[0, 0, 0, 0, 0], .cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.nil _))))), by simp [z5]⟩, rfl⟩
theorem z3_ok (S : ℝ) : Sem ξ S z3 0 ∧ z3.a.length = 3 :=
  ⟨⟨[0, 0, 0], .cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.nil _))), by simp [z3]⟩, rfl⟩
theorem lin4_ok (hξ : ∀ i, |ξ i| ≤ 1) {t ρ p f} (ht : Nr t ρ) (hp : M4 ξ p f) {q : Mo} {g : ℝ} (hq : Sem ξ (2 ^ 80) q g) (hl : q.a.length = 5) :
    Sem ξ (2 ^ 80) (lin t p q) (g + dot ρ f) ∧ (lin t p q).a.length = 5 := by
  induction ht generalizing p f q g with
  | nil => simpa [lin, dot] using ⟨hq, hl⟩
  | @cons t ρ ts ρs a _ ih => cases hp with
    | nil => simpa [lin, dot] using ⟨hq, hl⟩
    | @cons p f ps fs b bs =>
      have k : Sem ξ (2 ^ 80) (p.sm t 3) (ρ * f) := by
        have := b.1.sm hξ (e := 3) (by simpa using a); rwa [← pow_add] at this
      have := ih bs (hq.add k (by rw [hl, sm_len, b.2])) (addl hl (by rw [sm_len, b.2]))
      rwa [add_assoc] at this
theorem ln_ok (hξ : ∀ i, |ξ i| ≤ 1) {t ρ p f} (ht : Nr t ρ) (hp : M4 ξ p f) {c : Mo → Bool} (hc : ln t p c = true) : ∃ q, c q = true ∧ M ξ 4 q (dot ρ f) := by
  obtain ⟨a, b⟩ := lin4_ok hξ ht hp (z5_ok _).1 (z5_ok 1 (ξ := ξ)).2
  rw [zero_add] at a
  exact nk_ok hξ (by norm_num) (a.cg (by norm_num)) b hc

/-! ## The node majorant -/

/-- model of degree two with scale `σ` -/
def S2 (ξ : Fin 3 → ℝ) (σ : ℝ) (p : Mo) (f : ℝ) : Prop := Sem ξ σ p f ∧ p.a.length = 3
theorem cut_ok (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : M ξ 4 p f) {c : Mo → ℕ → Bool} (hc : cut p c = true) :
    ∃ (q : Mo) (e : ℕ) (g : ℝ), c q e = true ∧ S2 ξ (2 ^ 40) q g ∧ |f - g| ≤ e / 2 ^ 40 := by
  rw [cut, fM_eq, fN_eq] at hc
  obtain ⟨⟨l, a, b⟩, d⟩ := h
  refine ⟨_, _, (l.take 3).sum / 2 ^ 40, hc, ⟨⟨_, a.take 3, by rw [mul_div_cancel₀ _ (by positivity)]; simp⟩, by simp [d]⟩, ?_⟩
  have := (a.bd hξ).take 3
  rw [show f - (l.take 3).sum / 2 ^ 40 = (2 ^ 40 * f - l.sum + (l.sum - (l.take 3).sum)) / 2 ^ 40 by field_simp; ring, abs_div, abs_of_pos p40]
  gcongr; rw [sumN_eq, Nat.cast_add, add_comm]; exact (abs_add_le _ _).trans (by linarith)
theorem S2.sh {q g} (h : S2 ξ (2 ^ 40) q g) (z : ℤ) : S2 ξ (2 ^ 40) (q.add (cM 2 z 0)) (g + z / 2 ^ 40) := by
  have k := cM_ok (ξ := ξ) 2 (z := z) (e := 0) (f := z / 2 ^ 40) (by rw [mul_div_cancel₀ _ (by positivity)]; simp)
  exact ⟨h.1.add k.1 (by rw [h.2, k.2]), addl h.2 k.2⟩
/-! ## Entries -/

/-- a function value and its two derivatives, scale `2^60` -/
structure T3.ok (t : T3) (f x y : ℝ) : Prop where
  f1 : |2 ^ 60 * f - t.f| ≤ 4
  x1 : |2 ^ 60 * x - t.x| ≤ 4
  y1 : |2 ^ 60 * y - t.y| ≤ 4
  f2 : |f| ≤ 4
  x2 : |x| ≤ 4
  y2 : |y| ≤ 4
theorem S2.smul (hξ : ∀ i, |ξ i| ≤ 1) {p f} (h : S2 ξ (2 ^ 40) p f) {ρ : ℝ} {t : ℤ} {e : ℕ} (k : |2 ^ 40 * ρ - t| ≤ (e : ℝ)) : S2 ξ (2 ^ 80) (p.sm t e) (ρ * f) := by
  have := h.1.sm hξ (u := 2 ^ 40) (ρ := ρ) (t := t) (e := e) k; rw [← pow_add] at this
  exact ⟨this, by rw [sm_len, h.2]⟩
theorem S2.add {σ p q f g} (h : S2 ξ σ p f) (h' : S2 ξ σ q g) : S2 ξ σ (p.add q) (f + g) := ⟨h.1.add h'.1 (by rw [h.2, h'.2]), addl h.2 h'.2⟩
theorem S2.sc {σ p f g} (h : S2 ξ σ p f) (e : f = g) : S2 ξ σ p g := e ▸ h

theorem entP_ok (hξ : ∀ i, |ξ i| ≤ 1) {A B C J : Mo} {m : Nm} (hA : S2 ξ (2 ^ 40) A m.a) (hB : S2 ξ (2 ^ 40) B m.b) (hC : S2 ξ (2 ^ 40) C m.d) (hJ : S2 ξ (2 ^ 40) J m.j) {v : Nf} {i : ℕ} {F X Y : ℤ}
    (hF : |2 ^ 60 * (-(383818 / 100000) * (v.W * v.f i)) - F| ≤ 32197120) (F0 : |-(383818 / 100000) * (v.W * v.f i)| ≤ 16) (hX : |2 ^ 60 * (v.W * v.x i) - X| ≤ 8388672) (X0 : |v.W * v.x i| ≤ 16) (hY : |2 ^ 60 * (v.W * v.y i) - Y| ≤ 8388672) (Y0 : |v.W * v.y i| ≤ 16)
    {g : List T3} {js : List ℕ} (hg : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) g js) {Φ : ℕ → ℝ} {os : List Mo} {js' : List ℕ} (ho : List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (Φ k)) os js') (pre : js' <+: js) {c : List Mo → Bool}
    (hc : entP F X Y A B C J g os c = true) : ∃ os', c os' = true ∧ List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (Φ k + v.δ m i k)) os' js' := by
  induction hg generalizing os js' c with
  | nil => cases ho with
    | nil => exact ⟨[], by simpa [entP] using hc, .nil⟩
    | cons => simp at pre
  | @cons t k g js h _ ih => cases ho with
    | nil => exact ⟨[], by simpa [entP] using hc, .nil⟩
    | @cons o k' os js' u us =>
      rw [List.cons_prefix_cons] at pre
      obtain ⟨rfl, pre⟩ := pre
      simp only [entP, fZ_eq, fM_eq] at hc
      obtain ⟨os', e, r⟩ := ih us pre hc
      refine ⟨_, e, .cons (S2.sc ((((u.add (hA.smul hξ (pr_ok 33 (by norm_num) hX X0 h.x1 h.x2))).add (hB.smul hξ (pr2_ok hX X0 h.x1 h.x2 hY Y0 h.y1 h.y2))).add (hC.smul hξ (pr_ok 33 (by norm_num) hY Y0 h.y1 h.y2))).add (hJ.smul hξ (pr_ok 123 (by norm_num) hF F0 h.f1 h.f2))) ?_) r⟩
      rw [Nf.δ]; ring

theorem entsP_ok (hξ : ∀ i, |ξ i| ≤ 1) {A B C J : Mo} {m : Nm} (hA : S2 ξ (2 ^ 40) A m.a) (hB : S2 ξ (2 ^ 40) B m.b) (hC : S2 ξ (2 ^ 40) C m.d) (hJ : S2 ξ (2 ^ 40) J m.j) {v : Nf} {w : ℤ} (hw : |2 ^ 60 * v.W - w| ≤ 2097152) (W0 : |v.W| ≤ 1)
    {g : List T3} {js : List ℕ} (hg : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) g js) {Φ : ℕ → ℕ → ℝ} {K : ℕ → List ℕ} {gs : List T3} {is : List ℕ} (hs : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) gs is)
    {os : List (List Mo)} (ho : List.Forall₂ (fun o i => List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (Φ i k)) o (K i)) os is) (pre : ∀ i ∈ is, K i <+: js) {c : List (List Mo) → Bool} (hc : entsP w A B C J g gs os c = true) :
    ∃ os', c os' = true ∧ List.Forall₂ (fun o i => List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (Φ i k + v.δ m i k)) o (K i)) os' is := by
  induction hs generalizing os c with
  | nil => cases ho; exact ⟨[], by simpa [entsP] using hc, .nil⟩
  | @cons t i gs is h _ ih => cases ho with
    | @cons o _ os _ u us =>
      simp only [entsP, fZ_eq] at hc
      have b (z : ℝ) (hz : |z| ≤ 4) : |v.W * z| ≤ 4 := by rw [abs_mul]; exact (mul_le_mul W0 hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
      obtain ⟨o', hc, r⟩ := entP_ok hξ hA hB hC hJ (i := i) (wgl_ok hw W0 h.f1 h.f2) (by rw [abs_mul, abs_of_neg (by norm_num : -(383818 / 100000 : ℝ) < 0)]; linarith [b _ h.f2])
        (wgt_ok hw W0 h.x1 h.x2) ((b _ h.x2).trans (by norm_num)) (wgt_ok hw W0 h.y1 h.y2) ((b _ h.y2).trans (by norm_num)) hg u (pre i (by simp)) hc
      obtain ⟨os', hc, rs⟩ := ih us (fun k hk => pre k (by simp [hk])) hc
      exact ⟨_, hc, .cons r rs⟩

theorem meanP_ok (hξ : ∀ i, |ξ i| ≤ 1) {J : Mo} {j : ℝ} (hJ : S2 ξ (2 ^ 40) J j) {v : Nf} {w : ℤ} (hw : |2 ^ 60 * v.W - w| ≤ 2097152) (W0 : |v.W| ≤ 1) {g : List T3} {js : List ℕ} (hg : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) g js)
    {φ : ℕ → ℝ} {os : List Mo} (ho : List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (φ k)) os js) {c : List Mo → Bool} (hc : meanP w J g os c = true) : ∃ os', c os' = true ∧ List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (φ k + v.W * v.f k * j)) os' js := by
  induction hg generalizing os c with
  | nil => cases ho; exact ⟨[], by simpa [meanP] using hc, .nil⟩
  | @cons t i gs is h _ ih => cases ho with
    | @cons o _ os _ u us =>
      simp only [meanP, fZ_eq, fM_eq] at hc
      obtain ⟨os', hc, rs⟩ := ih us hc
      exact ⟨_, hc, .cons (u.add (hJ.smul hξ (pr_ok 9 (by norm_num) hw (W0.trans (by norm_num)) h.f1 h.f2))) rs⟩

/-! ## One node -/

/-- the index lists of the even and of the odd block -/
def ev5 : List ℕ := [0, 1, 2, 3, 4]
def od3 : List ℕ := [5, 6, 7]
def Kev (i : ℕ) : List ℕ := List.range (i + 1)
def Kod (i : ℕ) : List ℕ := List.range' 5 (i - 4)
theorem Kev_pre : ∀ i ∈ ev5, Kev i <+: ev5 := by decide
theorem Kod_pre : ∀ i ∈ od3, Kod i <+: od3 := by decide
def Blk (ξ : Fin 3 → ℝ) (σ : ℝ) (K : ℕ → List ℕ) (is : List ℕ) (os : List (List Mo)) (Φ : ℕ → ℕ → ℝ) : Prop := List.Forall₂ (fun o i => List.Forall₂ (fun o k => S2 ξ σ o (Φ i k)) o (K i)) os is
/-- meaning of the accumulators: entries `Φ`, means `φ`, and a sum `u` of errors -/
structure Ac.ok (ξ : Fin 3 → ℝ) (σ : ℝ) (a : Ac) (Φ : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (u : ℝ) : Prop where
  P : Blk ξ σ Kev ev5 a.P Φ
  Q : Blk ξ σ Kod od3 a.Q Φ
  h : List.Forall₂ (fun o k => S2 ξ σ o (φ k)) a.h ev5
  U : u ≤ a.U / 2 ^ 100
/-- the real polynomials in the node -/
structure Nw where
  (w y x z : List ℝ)
structure Nt.ok (d : Nt) (p : Nw) (v : Nf) : Prop where
  w : Nr d.w p.w
  y : Nr d.y p.y
  x : Nr d.x p.x
  z : Nr d.z p.z
  W : |2 ^ 60 * v.W - d.W| ≤ 2097152
  W0 : 0 ≤ v.W
  W1 : v.W ≤ 1
  g : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) d.g ev5
  o : List.Forall₂ (fun t k => T3.ok t (v.f k) (v.x k) (v.y k)) d.o od3
/-- the four functions from the numerators -/
noncomputable def c4 (n₁ n₂ n₃ n₄ s : ℝ) : ℝ × ℝ × ℝ × ℝ := (n₁ * s, n₂ * s, n₃ * s, n₄ * (s * s) * s)

theorem fin4_ok (hξ : ∀ i, |ξ i| ≤ 1) {d : Nt} {p : Nw} {v : Nf} (hd : d.ok p v) {iw m₁ m₂ m₃ m₄ : Mo} {n₁ n₂ n₃ n₄ s : ℝ} (hs : M ξ 4 iw s) (h1 : M ξ 4 m₁ n₁) (h2 : M ξ 4 m₂ n₂) (h3 : M ξ 4 m₃ n₃) (h4 : M ξ 4 m₄ n₄)
    {a : Ac} {Φ : ℕ → ℕ → ℝ} {φ : ℕ → ℝ} {u : ℝ} (ha : a.ok ξ (2 ^ 80) Φ φ u) {c : Ac → Bool} (hc : fin4 d iw m₁ m₂ m₃ m₄ a c = true) :
    ∃ (a' : Ac) (m : Nm), c a' = true ∧ m.ok (c4 n₁ n₂ n₃ n₄ s) ∧ a'.ok ξ (2 ^ 80) (fun i k => Φ i k + v.δ m i k) (fun k => φ k + v.W * v.f k * m.j) (u + v.W * m.e) := by
  rw [fin4] at hc
  obtain ⟨_, hc, A⟩ := mn_ok hξ h1 hs hc
  obtain ⟨_, hc, B⟩ := mn_ok hξ h2 hs hc
  obtain ⟨_, hc, D⟩ := mn_ok hξ h3 hs hc
  obtain ⟨_, hc, i2⟩ := mn_ok hξ hs hs hc
  obtain ⟨_, hc, J⟩ := mn_ok hξ h4 i2 hc
  obtain ⟨_, hc, J⟩ := mn_ok hξ J hs hc
  obtain ⟨_, e1, a1, hc, A, E1⟩ := cut_ok hξ A hc
  obtain ⟨_, e2, b1, hc, B, E2⟩ := cut_ok hξ B hc
  obtain ⟨_, e3, d1, hc, D, E3⟩ := cut_ok hξ D hc
  obtain ⟨_, e4, j1, hc, J, E4⟩ := cut_ok hξ J hc
  simp only [fM_eq] at hc
  have A' := (A.sh (Int.ofNat (e1 + e2))).sc (g := a1 + ((e1 : ℝ) / 2 ^ 40 + e2 / 2 ^ 40)) (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  have D' := (D.sh (Int.ofNat (e3 + e2))).sc (g := d1 + ((e3 : ℝ) / 2 ^ 40 + e2 / 2 ^ 40)) (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  have J' := (J.sh (-Int.ofNat e4)).sc (g := j1 + -((e4 : ℝ) / 2 ^ 40)) (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  set m : Nm := ⟨a1 + ((e1 : ℝ) / 2 ^ 40 + e2 / 2 ^ 40), b1, d1 + ((e3 : ℝ) / 2 ^ 40 + e2 / 2 ^ 40), j1 + -((e4 : ℝ) / 2 ^ 40), (e4 : ℝ) / 2 ^ 40⟩ with hm
  have W1 : |v.W| ≤ 1 := by rw [abs_of_nonneg hd.W0]; exact hd.W1
  obtain ⟨P, hc, kP⟩ := entsP_ok hξ (m := m) A' B D' J' hd.W W1 hd.g hd.g ha.P Kev_pre hc
  obtain ⟨Q, hc, kQ⟩ := entsP_ok hξ (m := m) A' B D' J' hd.W W1 hd.o hd.o ha.Q Kod_pre hc
  obtain ⟨H, hc, kh⟩ := meanP_ok hξ (j := m.j) J' hd.W W1 hd.g ha.h hc
  rw [fN_eq] at hc
  refine ⟨_, m, hc, maj_ok E1 E2 E3 E4, kP, kQ, kh, ?_⟩
  have w1 : 2 ^ 60 * v.W ≤ ((d.W.toNat + 2097152 : ℕ) : ℝ) := by
    have a := (abs_le.1 hd.W).2; have b : (d.W : ℝ) ≤ (d.W.toNat : ℕ) := by exact_mod_cast Int.self_le_toNat d.W
    rw [Nat.cast_add]; norm_num only [Nat.cast_ofNat]; linarith
  have w2 : v.W * ((e4 : ℝ) / 2 ^ 40) ≤ (e4 * (d.W.toNat + 2097152) : ℕ) / 2 ^ 100 := by
    rw [le_div_iff₀ (by positivity), Nat.cast_mul]
    calc v.W * ((e4 : ℝ) / 2 ^ 40) * 2 ^ 100 = e4 * (2 ^ 60 * v.W) := by ring
      _ ≤ _ := by gcongr
  have := ha.U
  have he : m.e = (e4 : ℝ) / 2 ^ 40 := rfl
  rw [he, Nat.cast_add, add_div]; linarith

/-- values at a trapezoid node -/
noncomputable def tr4C (W Y X C J : List ℝ) (b : ℝ) (p : Nw) : ℝ × ℝ × ℝ × ℝ := c4 (b * (1 / dot p.w C)) (dot p.x X) (dot p.y Y) (dot p.w J) (1 / √(dot p.w W))
/-- values at a triangle node -/
noncomputable def tg4C (W Y X Z : List ℝ) (k : ℝ) (p : Nw) : ℝ × ℝ × ℝ × ℝ := c4 (dot p.z Z) (dot p.x X) (dot p.y Y) k (1 / √(dot p.w W))
/-- a step adds one node -/
def StepOk (ξ : Fin 3 → ℝ) (step : Nt → Ac → (Ac → Bool) → Bool) (C : Nw → ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∀ {d : Nt} {p : Nw} {v : Nf}, d.ok p v → ∀ {a : Ac} {Φ : ℕ → ℕ → ℝ} {φ : ℕ → ℝ} {u : ℝ}, a.ok ξ (2 ^ 80) Φ φ u → ∀ {c : Ac → Bool}, step d a c = true →
    ∃ (a' : Ac) (m : Nm), c a' = true ∧ m.ok (C p) ∧ a'.ok ξ (2 ^ 80) (fun i k => Φ i k + v.δ m i k) (fun k => φ k + v.W * v.f k * m.j) (u + v.W * m.e)
theorem trStep_ok (hξ : ∀ i, |ξ i| ≤ 1) {Wm Ym Xm Cm Jm : List Mo} {bm : Mo} {W Y X C J : List ℝ} {b : ℝ} (hW : M4 ξ Wm W) (hY : M4 ξ Ym Y) (hX : M4 ξ Xm X) (hC : M4 ξ Cm C) (hJ : M4 ξ Jm J) (hb : M ξ 4 bm b) :
    StepOk ξ (trStep Wm Ym Xm Cm Jm bm) (tr4C W Y X C J b) := by
  intro d p v hd a Φ φ u ha c hc
  rw [trStep] at hc
  obtain ⟨_, hc, ct⟩ := ln_ok hξ hd.w hC hc
  obtain ⟨_, hc, ic, -⟩ := invn4_ok hξ ct hc
  obtain ⟨_, hc, w⟩ := ln_ok hξ hd.w hW hc
  obtain ⟨_, hc, iw, -⟩ := isqn4_ok hξ w hc
  obtain ⟨_, hc, n22⟩ := ln_ok hξ hd.y hY hc
  obtain ⟨_, hc, n12⟩ := ln_ok hξ hd.x hX hc
  obtain ⟨_, hc, n11⟩ := mn_ok hξ hb ic hc
  obtain ⟨_, hc, nj⟩ := ln_ok hξ hd.w hJ hc
  exact fin4_ok hξ hd iw n11 n12 n22 nj ha hc
theorem tgStep_ok (hξ : ∀ i, |ξ i| ≤ 1) {Wm Ym Xm Zm : List Mo} {km : Mo} {W Y X Z : List ℝ} {k : ℝ} (hW : M4 ξ Wm W) (hY : M4 ξ Ym Y) (hX : M4 ξ Xm X) (hZ : M4 ξ Zm Z) (hk : M ξ 4 km k) :
    StepOk ξ (tgStep Wm Ym Xm Zm km) (tg4C W Y X Z k) := by
  intro d p v hd a Φ φ u ha c hc
  rw [tgStep] at hc
  obtain ⟨_, hc, w⟩ := ln_ok hξ hd.w hW hc
  obtain ⟨_, hc, iw, -⟩ := isqn4_ok hξ w hc
  obtain ⟨_, hc, n22⟩ := ln_ok hξ hd.y hY hc
  obtain ⟨_, hc, n12⟩ := ln_ok hξ hd.x hX hc
  obtain ⟨_, hc, n11⟩ := ln_ok hξ hd.z hZ hc
  exact fin4_ok hξ hd iw n11 n12 n22 hk ha hc

/-! ## One row of nodes -/

/-- a real node with a node model -/
abbrev Nx := (Nw × Nf) × Nm
noncomputable def sΦ (l : List Nx) (i k : ℕ) : ℝ := (l.map fun q => q.1.2.δ q.2 i k).sum
noncomputable def sφ (l : List Nx) (k : ℕ) : ℝ := (l.map fun q => q.1.2.W * q.1.2.f k * q.2.j).sum
noncomputable def sU (l : List Nx) : ℝ := (l.map fun q => q.1.2.W * q.2.e).sum
theorem Ac.ok.cg {σ a Φ φ u Φ' φ' u'} (h : Ac.ok ξ σ a Φ φ u) (h1 : ∀ i k, Φ i k = Φ' i k) (h2 : ∀ k, φ k = φ' k) (h3 : u = u') : Ac.ok ξ σ a Φ' φ' u' := by
  obtain rfl : Φ = Φ' := funext fun i => funext (h1 i); obtain rfl : φ = φ' := funext h2; exact h3 ▸ h
theorem nodes_ok {step : Nt → Ac → (Ac → Bool) → Bool} {C : Nw → ℝ × ℝ × ℝ × ℝ} (hs : StepOk ξ step C) {nd : List Nt} {nv : List (Nw × Nf)} (hn : List.Forall₂ (fun d q => Nt.ok d q.1 q.2) nd nv) {a : Ac} {Φ : ℕ → ℕ → ℝ} {φ : ℕ → ℝ} {u : ℝ} (ha : a.ok ξ (2 ^ 80) Φ φ u)
    {c : Ac → Bool} (hc : nodes step nd a c = true) : ∃ (a' : Ac) (l : List Nx), c a' = true ∧ l.map Prod.fst = nv ∧ (∀ q ∈ l, q.2.ok (C q.1.1)) ∧ a'.ok ξ (2 ^ 80) (fun i k => Φ i k + sΦ l i k) (fun k => φ k + sφ l k) (u + sU l) := by
  induction hn generalizing a Φ φ u c with
  | nil => exact ⟨a, [], hc, rfl, by simp, ha.cg (by simp [sΦ]) (by simp [sφ]) (by simp [sU])⟩
  | @cons d q nd nv h _ ih =>
    rw [nodes] at hc
    obtain ⟨a1, m, hc, k, h1⟩ := hs h ha hc
    obtain ⟨a2, l, hc, e, k', h2⟩ := ih h1 hc
    exact ⟨a2, (q, m) :: l, hc, by rw [List.map_cons, e], List.forall_mem_cons.2 ⟨k, k'⟩, h2.cg (fun i k => by simp only [sΦ, List.map_cons, List.sum_cons]; ring) (fun k => by simp only [sφ, List.map_cons, List.sum_cons]; ring) (by simp only [sU, List.map_cons, List.sum_cons]; ring)⟩
theorem ac0_ok : ac0.ok ξ (2 ^ 80) (fun _ _ => 0) (fun _ => 0) 0 := by
  have z : S2 ξ (2 ^ 80) z3 0 := z3_ok _
  refine ⟨?_, ?_, ?_, by simp [ac0]⟩
  · simp only [Blk, ac0, ev5, Kev, List.range, List.range.loop, List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
  · simp only [Blk, ac0, od3, Kod, List.range', List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
  · simp only [ac0, ev5, List.forall₂_cons, List.forall₂_nil_left_iff, z, and_self, and_true]
theorem nmL_ok (hξ : ∀ i, |ξ i| ≤ 1) {os : List Mo} {js : List ℕ} {φ : ℕ → ℝ} (h : List.Forall₂ (fun o k => S2 ξ (2 ^ 80) o (φ k)) os js) {c : List Mo → Bool} (hc : nmL os c = true) : ∃ os', c os' = true ∧ List.Forall₂ (fun o k => S2 ξ (2 ^ 40) o (φ k)) os' js := by
  induction h generalizing c with
  | nil => exact ⟨[], hc, .nil⟩
  | cons a _ ih =>
    rw [nmL] at hc
    obtain ⟨q, hc, k⟩ := nk_ok hξ (D := 2) (k := 40) (by norm_num) (f := φ _) (a.1.cg rfl) a.2 hc
    obtain ⟨os', hc, r⟩ := ih hc; exact ⟨_, hc, .cons k r⟩
theorem nmLL_ok (hξ : ∀ i, |ξ i| ≤ 1) {K : ℕ → List ℕ} {os : List (List Mo)} {is : List ℕ} {Φ : ℕ → ℕ → ℝ} (h : Blk ξ (2 ^ 80) K is os Φ) {c : List (List Mo) → Bool} (hc : nmLL os c = true) : ∃ os', c os' = true ∧ Blk ξ (2 ^ 40) K is os' Φ := by
  unfold Blk at *
  induction h generalizing c with
  | nil => exact ⟨[], hc, .nil⟩
  | cons a _ ih =>
    rw [nmLL] at hc
    obtain ⟨q, hc, k⟩ := nmL_ok hξ a hc
    obtain ⟨os', hc, r⟩ := ih hc; exact ⟨_, hc, .cons k r⟩
/-- **One row of nodes.** The accumulators enclose the sums over node models that satisfy the nodewise statement. -/
theorem rowS_ok (hξ : ∀ i, |ξ i| ≤ 1) {step : Nt → Ac → (Ac → Bool) → Bool} {C : Nw → ℝ × ℝ × ℝ × ℝ} (hs : StepOk ξ step C) {nd : List Nt} {nv : List (Nw × Nf)} (hn : List.Forall₂ (fun d q => Nt.ok d q.1 q.2) nd nv)
    {c : Ac → Bool} (hc : rowS step nd c = true) : ∃ (a : Ac) (l : List Nx), c a = true ∧ l.map Prod.fst = nv ∧ (∀ q ∈ l, q.2.ok (C q.1.1)) ∧ a.ok ξ (2 ^ 40) (sΦ l) (sφ l) (sU l) := by
  rw [rowS] at hc
  obtain ⟨a, l, hc, e, k, h⟩ := nodes_ok hs hn ac0_ok hc
  obtain ⟨P, hc, kP⟩ := nmLL_ok hξ h.P hc
  obtain ⟨Q, hc, kQ⟩ := nmLL_ok hξ h.Q hc
  obtain ⟨H, hc, kh⟩ := nmL_ok hξ h.h hc
  exact ⟨_, l, hc, e, k, Ac.ok.cg ⟨kP, kQ, kh, h.U⟩ (fun _ _ => zero_add _) (fun _ => zero_add _) (zero_add _)⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.fin4_ok
