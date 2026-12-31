/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Engine

/-! The meaning of the packed Taylor models and the correctness of sum, product, rounding, `1/f` and `1/√f`, and of one row of nodes. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Finset

@[simp] theorem fN_eq (n : Nat) (c : Nat → Bool) : fN n c = c n := by cases n <;> rfl
@[simp] theorem fZ_eq (z : Int) (c : Int → Bool) : fZ z c = c z := by cases z <;> simp [fZ]
@[simp] theorem fNs_eq (l : List Nat) (c : List Nat → Bool) : fNs l c = c l := by induction l generalizing c <;> simp [fNs, *]
@[simp] theorem fZs_eq (l : List Int) (c : List Int → Bool) : fZs l c = c l := by induction l generalizing c <;> simp [fZs, *]
@[simp] theorem fM_eq (p : Mo) (c : Mo → Bool) : fM p c = c p := by simp [fM]

/-- a signed monomial `c x₀^a x₁^b x₂^d` -/
structure Tm where
  c : ℤ
  a : ℕ
  b : ℕ
  d : ℕ
namespace Tm
def deg (t : Tm) : ℕ := t.a + t.b + t.d
def slot (t : Tm) : ℕ := t.b + 8 * t.d
def mo (ξ : Fin 3 → ℝ) (t : Tm) : ℝ := ξ 0 ^ t.a * ξ 1 ^ t.b * ξ 2 ^ t.d
def mul (t u : Tm) : Tm := ⟨t.c * u.c, t.a + u.a, t.b + u.b, t.d + u.d⟩
end Tm
/-- `Σ c g(t)` -/
def ev {R : Type*} [Ring R] (g : Tm → R) (L : List Tm) : R := (L.map fun t => (t.c : R) * g t).sum
def nrm (L : List Tm) : ℕ := (L.map fun t => t.c.natAbs).sum
def enc (L : List Tm) : ℤ := ev (fun t => (B : ℤ) ^ t.slot) L

section
variable {R : Type*} [CommRing R] (g : Tm → R)
@[simp] theorem ev_nil : ev g [] = 0 := rfl
@[simp] theorem ev_cons (t : Tm) (L) : ev g (t :: L) = t.c * g t + ev g L := by simp [ev]
theorem ev_app (L M) : ev g (L ++ M) = ev g L + ev g M := by simp [ev]
theorem ev_sm (z : ℤ) (L : List Tm) (h : ∀ t : Tm, g ⟨z * t.c, t.a, t.b, t.d⟩ = g t) : ev g (L.map fun t => ⟨z * t.c, t.a, t.b, t.d⟩) = z * ev g L := by
  induction L with | nil => simp | cons t L ih => simp only [List.map_cons, ev_cons, ih, h]; push_cast; ring
theorem ev_mul1 (t : Tm) (L : List Tm) (h : ∀ u : Tm, g (t.mul u) = g t * g u) : ev g (L.map t.mul) = t.c * g t * ev g L := by
  induction L with | nil => simp | cons u L ih => rw [List.map_cons, ev_cons, ih, h, ev_cons]; simp only [Tm.mul]; push_cast; ring
def mulL : List Tm → List Tm → List Tm | [], _ => [] | t :: L, M => M.map t.mul ++ mulL L M
theorem ev_mul (L M : List Tm) (h : ∀ t u : Tm, g (t.mul u) = g t * g u) : ev g (mulL L M) = ev g L * ev g M := by
  induction L with | nil => simp [mulL] | cons t L ih => rw [mulL, ev_app, ih, ev_mul1 g t M (h t), ev_cons]; ring
end
theorem nrm_app (L M) : nrm (L ++ M) = nrm L + nrm M := by simp [nrm]
@[simp] theorem nrm_cons (t : Tm) (L) : nrm (t :: L) = t.c.natAbs + nrm L := by simp [nrm]
theorem nrm_mul (L M : List Tm) : nrm (mulL L M) = nrm L * nrm M := by
  have h (t : Tm) : ∀ M, nrm (M.map t.mul) = t.c.natAbs * nrm M := fun M => by
    induction M with | nil => simp [nrm] | cons u M ih => simp [ih, Tm.mul, Int.natAbs_mul, mul_add]
  induction L with | nil => simp [mulL, nrm] | cons t L ih => rw [mulL, nrm_app, ih, h, nrm_cons]; ring
theorem mem_mul {L M : List Tm} {t : Tm} (h : t ∈ mulL L M) : ∃ u ∈ L, ∃ v ∈ M, t = u.mul v := by
  induction L with
  | nil => simp [mulL] at h
  | cons u L ih =>
    rw [mulL, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, e⟩ | h
    · exact ⟨u, by simp, v, hv, e.symm⟩
    · obtain ⟨u', a, v, b, e⟩ := ih h; exact ⟨u', by simp [a], v, b, e⟩

variable {ξ : Fin 3 → ℝ}
/-- the packed integer `A` is a homogeneous part of degree `j` with coefficient sum `≤ N` and value `x` -/
def Lay (ξ : Fin 3 → ℝ) (j : ℕ) (A : ℤ) (N : ℕ) (x : ℝ) : Prop := ∃ L : List Tm, (∀ t ∈ L, t.deg = j) ∧ enc L = A ∧ nrm L ≤ N ∧ ev (Tm.mo ξ) L = x
theorem Lay.zero (j : ℕ) : Lay ξ j 0 0 0 := ⟨[], by simp, rfl, le_rfl, rfl⟩
theorem Lay.one : Lay ξ 0 1 1 1 := ⟨[⟨1, 0, 0, 0⟩], by simp [Tm.deg], by rw [enc, ev_cons, ev_nil]; simp [Tm.slot], by simp [nrm], by simp [Tm.mo]⟩
theorem Lay.add {j A N x A' N' x'} (h : Lay ξ j A N x) (h' : Lay ξ j A' N' x') : Lay ξ j (Int.add A A') (Nat.add N N') (x + x') := by
  obtain ⟨L, a, b, c, d⟩ := h; obtain ⟨L', a', b', c', d'⟩ := h'
  exact ⟨L ++ L', fun t ht => (List.mem_append.1 ht).elim (a t) (a' t), by simp only [enc] at *; rw [ev_app, b, b']; rfl, by rw [nrm_app]; exact Nat.add_le_add c c', by rw [ev_app, d, d']⟩
theorem Lay.sm {j A N x} (z : ℤ) (h : Lay ξ j A N x) : Lay ξ j (Int.mul z A) (Nat.mul z.natAbs N) (z * x) := by
  obtain ⟨L, a, b, c, d⟩ := h
  refine ⟨L.map fun t => ⟨z * t.c, t.a, t.b, t.d⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨t, ht, rfl⟩; exact a t ht
  · simp only [enc] at *; rw [ev_sm _ _ _ fun t => rfl, b]; rfl
  · have : nrm (L.map fun t => (⟨z * t.c, t.a, t.b, t.d⟩ : Tm)) = z.natAbs * nrm L := by
      clear a b c d; induction L with | nil => simp [nrm] | cons u M ih => simp [ih, Int.natAbs_mul, mul_add]
    rw [this]; exact Nat.mul_le_mul_left _ c
  · rw [ev_sm _ _ _ fun t => rfl, d]
theorem Lay.mul {i j A N x A' N' x'} (h : Lay ξ i A N x) (h' : Lay ξ j A' N' x') : Lay ξ (i + j) (Int.mul A A') (Nat.mul N N') (x * x') := by
  obtain ⟨L, a, b, c, d⟩ := h; obtain ⟨L', a', b', c', d'⟩ := h'
  refine ⟨mulL L L', fun t ht => ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul ht; have := a u hu; have := a' v hv; simp only [Tm.deg, Tm.mul] at *; omega
  · simp only [enc] at *; rw [ev_mul _ _ _ fun t u => by simp only [Tm.slot, Tm.mul, ← pow_add]; congr 1; ring, b, b']; rfl
  · rw [nrm_mul]; exact Nat.mul_le_mul c c'
  · rw [ev_mul _ _ _ fun t u => by simp only [Tm.mo, Tm.mul, pow_add]; ring, d, d']
theorem mul_le_one₀' {a b : ℝ} (h : a ≤ 1) (h0 : 0 ≤ b) (h' : b ≤ 1) : a * b ≤ 1 := by nlinarith
theorem Lay.le (hξ : ∀ i, |ξ i| ≤ 1) {j A N x} (h : Lay ξ j A N x) : |x| ≤ N := by
  obtain ⟨L, -, -, c, rfl⟩ := h
  refine le_trans ?_ (Nat.cast_le.2 c); clear c
  have m (t : Tm) : |t.mo ξ| ≤ 1 := by
    simp only [Tm.mo, abs_mul, abs_pow]
    exact mul_le_one₀' (mul_le_one₀' (pow_le_one₀ (abs_nonneg _) (hξ 0)) (by positivity) (pow_le_one₀ (abs_nonneg _) (hξ 1))) (by positivity) (pow_le_one₀ (abs_nonneg _) (hξ 2))
  induction L with
  | nil => simp [nrm]
  | cons t L ih =>
    rw [ev_cons, nrm_cons, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (m t)
theorem Lay.const {A N x} (h : Lay ξ 0 A N x) : x = A := by
  obtain ⟨L, a, b, -, d⟩ := h
  subst b d
  unfold enc
  induction L with
  | nil => simp
  | cons t L ih =>
    have := a t (by simp); simp only [Tm.deg] at this
    rw [ev_cons, ev_cons, ih fun u hu => a u (by simp [hu])]
    simp [Tm.mo, Tm.slot, show t.a = 0 by omega, show t.b = 0 by omega, show t.d = 0 by omega]

/-! lists of homogeneous parts -/
def addR : List ℝ → List ℝ → List ℝ | x :: a, y :: b => (x + y) :: addR a b | _, _ => []
def smR (t : ℝ) (l : List ℝ) : List ℝ := l.map (t * ·)
def lmR : List ℝ → List ℝ → List ℝ | x :: a, y :: b => x * y :: addR (smR x b) (lmR a (y :: b)) | _, _ => []
inductive Rep (ξ : Fin 3 → ℝ) : ℕ → List Int → List Nat → List ℝ → Prop
  | nil (j) : Rep ξ j [] [] []
  | cons {j A N x a n l} : Lay ξ j A N x → Rep ξ (j + 1) a n l → Rep ξ j (A :: a) (N :: n) (x :: l)
theorem Rep.add {j a n l a' n' l'} (h : Rep ξ j a n l) (h' : Rep ξ j a' n' l') : Rep ξ j (addZ a a') (addN n n') (addR l l') := by
  induction h generalizing a' n' l' with
  | nil => simpa [addZ, addN, addR] using Rep.nil _
  | cons x _ ih => cases h' with
    | nil => simpa [addZ, addN, addR] using Rep.nil _
    | cons y t => exact .cons (x.add y) (ih t)
theorem Rep.sm {j a n l} (z : ℤ) (h : Rep ξ j a n l) : Rep ξ j (smZ z a) (smN z.natAbs n) (smR z l) := by
  induction h with | nil => exact .nil _ | cons x _ ih => exact .cons (x.sm z) ih
theorem Rep.smul {i j A N x a n l} (h : Rep ξ j a n l) (y : Lay ξ i A N x) : Rep ξ (i + j) (smZ A a) (smN N n) (smR x l) := by
  induction h with | nil => exact .nil _ | cons z _ ih => exact .cons (y.mul z) (by rw [← add_assoc] at ih; exact ih)
theorem Rep.mul {i j a n l a' n' l'} (h : Rep ξ i a n l) (h' : Rep ξ j a' n' l') : Rep ξ (i + j) (lmZ a a') (lmN n n') (lmR l l') := by
  induction h generalizing a' n' l' with
  | nil => cases h' <;> simpa [lmZ, lmN, lmR] using Rep.nil _
  | cons x t ih => cases h' with
    | nil => simpa [lmZ, lmN, lmR] using Rep.nil _
    | cons y t' =>
      refine .cons (x.mul y) (Rep.add ?_ ?_)
      · have := Rep.smul t' x; rwa [← add_assoc] at this
      · have := ih (.cons y t'); rwa [Nat.add_right_comm] at this
theorem Rep.take {j a n l} (h : Rep ξ j a n l) (d : ℕ) : Rep ξ j (a.take d) (n.take d) (l.take d) := by
  induction h generalizing d with
  | nil => simpa using Rep.nil _
  | cons x _ ih => cases d with | zero => simpa using Rep.nil _ | succ d => exact .cons x (ih d)
theorem Rep.len {j a n l} (h : Rep ξ j a n l) : n.length = a.length ∧ l.length = a.length := by
  induction h with | nil => simp | cons _ _ ih => simpa using ih
theorem Rep.dropLast {j a n l} (h : Rep ξ j a n l) : Rep ξ j a.dropLast n.dropLast l.dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.dropLast_eq_take, h.len.1, h.len.2]; exact h.take _

/-- elementwise bounds -/
def Bd (n : List Nat) (l : List ℝ) : Prop := List.Forall₂ (fun (m : ℕ) (x : ℝ) => |x| ≤ m) n l
theorem Rep.bd (hξ : ∀ i, |ξ i| ≤ 1) {j a n l} (h : Rep ξ j a n l) : Bd n l := by
  induction h with | nil => exact .nil | cons x _ ih => exact .cons (x.le hξ) ih
@[simp] theorem sumN_eq (l) : sumN l = l.sum := by induction l <;> simp_all [sumN]
theorem Bd.sum {n l} (h : Bd n l) : |l.sum| ≤ (n.sum : ℕ) := by
  induction h with | nil => simp | cons a _ ih => rw [List.sum_cons, List.sum_cons, Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add a ih)
theorem Bd.sm {n l} {m : ℕ} {x : ℝ} (y : |x| ≤ m) (h : Bd n l) : Bd (smN m n) (smR x l) := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (by rw [abs_mul]; rw [Nat.mul_eq, Nat.cast_mul]; gcongr) ih
theorem Bd.add {n l n' l'} (h : Bd n l) (h' : Bd n' l') : |l.sum + l'.sum - (addR l l').sum| + ((addN n n').sum : ℕ) ≤ n.sum + n'.sum ∧ Bd (addN n n') (addR l l') := by
  induction h generalizing n' l' with
  | nil => exact ⟨by simpa [addR, addN] using h'.sum, by exact List.Forall₂.nil⟩
  | cons a t ih => cases h' with
    | nil => exact ⟨by simpa [addR, addN] using (Bd.sum (.cons a t)), by exact List.Forall₂.nil⟩
    | cons b t' =>
      obtain ⟨i, k⟩ := ih t'
      refine ⟨?_, .cons (by rw [Nat.add_eq, Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add a b)) k⟩
      simp only [addR, addN, List.sum_cons, Nat.add_eq, Nat.cast_add]
      rw [show ∀ p q r s t : ℝ, p + q + (r + s) - (p + r + t) = q + s - t by intros; ring]; linarith
theorem smN_sum (m n) : (smN m n).sum = m * n.sum := by induction n <;> simp_all [smN, mul_add]
theorem smR_sum (x l) : (smR x l).sum = x * l.sum := by induction l <;> simp_all [smR, mul_add]
theorem Bd.mul {n l n' l'} (h : Bd n l) (h' : Bd n' l') : |l.sum * l'.sum - (lmR l l').sum| + ((lmN n n').sum : ℕ) ≤ n.sum * n'.sum ∧ Bd (lmN n n') (lmR l l') := by
  induction h with
  | nil => cases h' <;> exact ⟨by simp [lmR, lmN], by exact List.Forall₂.nil⟩
  | @cons m x n l a t ih => cases h' with
    | nil => exact ⟨by simp [lmR, lmN], by exact List.Forall₂.nil⟩
    | @cons m' y n' l' b t' =>
      obtain ⟨i, k⟩ := ih; obtain ⟨p, q⟩ := Bd.add (Bd.sm a t') k
      refine ⟨?_, .cons (by rw [abs_mul, Nat.mul_eq, Nat.cast_mul]; gcongr) q⟩
      rw [smR_sum, smN_sum, Nat.cast_mul] at p
      simp only [lmR, lmN, List.sum_cons, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at *
      rw [show ∀ s : ℝ, (x + l.sum) * (y + l'.sum) - (x * y + s) = (x * l'.sum + (lmR l (y :: l')).sum - s) + (l.sum * (y + l'.sum) - (lmR l (y :: l')).sum) by intros; ring]
      have := abs_add_le (x * l'.sum + (lmR l (y :: l')).sum - (addR (smR x l') (lmR l (y :: l'))).sum) (l.sum * (y + l'.sum) - (lmR l (y :: l')).sum)
      nlinarith
theorem Bd.take {n l} (h : Bd n l) (d : ℕ) : |l.sum - (l.take d).sum| ≤ ((n.drop d).sum : ℕ) := by
  induction h generalizing d with
  | nil => simp
  | cons a t ih => cases d with
    | zero => simpa using (Bd.sum (.cons a t))
    | succ d => simpa using ih d

/-- **Meaning of a model**: `s f` is the polynomial value up to `r`. -/
def Sem (ξ : Fin 3 → ℝ) (s : ℝ) (p : Mo) (f : ℝ) : Prop := ∃ l, Rep ξ 0 p.a p.n l ∧ |s * f - l.sum| ≤ p.r
theorem Sem.le (hξ : ∀ i, |ξ i| ≤ 1) {s p f} (h : Sem ξ s p f) : |s * f| ≤ sumN p.n + p.r := by
  obtain ⟨l, a, b⟩ := h; have := (a.bd hξ).sum; rw [sumN_eq]
  calc |s * f| = |l.sum + (s * f - l.sum)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add this b)
theorem addZ_len {ξ : Fin 3 → ℝ} {j a n l a' n' l'} (h : Rep ξ j a n l) (h' : Rep ξ j a' n' l') (e : a.length = a'.length) : (addR l l').sum = l.sum + l'.sum := by
  induction h generalizing a' n' l' with
  | nil => cases h' with | nil => simp [addR] | cons => simp at e
  | cons _ _ ih => cases h' with | nil => simp at e | cons _ t => simp only [addR, List.sum_cons, ih t (by simpa using e)]; ring
theorem Sem.add {s p q f g} (h : Sem ξ s p f) (h' : Sem ξ s q g) (e : p.a.length = q.a.length) : Sem ξ s (p.add q) (f + g) := by
  obtain ⟨l, a, b⟩ := h; obtain ⟨l', a', b'⟩ := h'
  refine ⟨_, a.add a', ?_⟩
  rw [addZ_len a a' e, Mo.add]; simp only [Nat.cast_add]
  rw [show s * (f + g) - (l.sum + l'.sum) = (s * f - l.sum) + (s * g - l'.sum) by ring]; exact (abs_add_le _ _).trans (add_le_add b b')
theorem Sem.sm (hξ : ∀ i, |ξ i| ≤ 1) {s p f} {u ρ : ℝ} {t : ℤ} {e : ℕ} (h : Sem ξ s p f) (k : |u * ρ - t| ≤ e) : Sem ξ (u * s) (p.sm t e) (ρ * f) := by
  have hle := h.le hξ
  obtain ⟨l, a, b⟩ := h
  refine ⟨_, a.sm t, ?_⟩
  rw [smR_sum, Mo.sm]; simp only [Nat.cast_add, Nat.cast_mul]
  rw [show u * s * (ρ * f) - t * l.sum = t * (s * f - l.sum) + (u * ρ - t) * (s * f) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · rw [Nat.cast_natAbs, Int.cast_abs]; gcongr
  · gcongr
theorem Sem.mul (hξ : ∀ i, |ξ i| ≤ 1) {s s' p q f g} (h : Sem ξ s p f) (h' : Sem ξ s' q g) : Sem ξ (s * s') (p.mul q) (f * g) := by
  obtain ⟨l, a, b⟩ := h; obtain ⟨l', a', b'⟩ := h'
  have m := (Bd.mul (a.bd hξ) (a'.bd hξ)).1; have b1 := (a.bd hξ).sum; have b2 := (a'.bd hξ).sum
  refine ⟨_, a.mul a', ?_⟩
  have hs : (lmN p.n q.n).sum ≤ p.n.sum * q.n.sum := by have := abs_nonneg (l.sum * l'.sum - (lmR l l').sum); exact_mod_cast (show (((lmN p.n q.n).sum : ℕ) : ℝ) ≤ p.n.sum * q.n.sum by linarith)
  simp only [Mo.mul, sumN_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs]
  rw [show s * s' * (f * g) - (lmR l l').sum = (l.sum * l'.sum - (lmR l l').sum) + l.sum * (s' * g - l'.sum) + l'.sum * (s * f - l.sum) + (s * f - l.sum) * (s' * g - l'.sum) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · linarith
  all_goals rw [abs_mul]; gcongr
theorem Sem.tr (hξ : ∀ i, |ξ i| ≤ 1) {s p f} (d : ℕ) (h : Sem ξ s p f) : Sem ξ s (p.tr d) f := by
  obtain ⟨l, a, b⟩ := h
  refine ⟨_, a.take d, ?_⟩
  have := (a.bd hξ).take d
  simp only [Mo.tr, sumN_eq, Nat.cast_add]
  calc |s * f - (l.take d).sum| = |(s * f - l.sum) + (l.sum - (l.take d).sum)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add b this)

theorem fl_lt (a k : ℕ) : a < (a / 2 ^ k + 1) * 2 ^ k := by rw [mul_comm]; exact Nat.lt_mul_div_succ a (by positivity)
theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by simpa using h
theorem ble_f {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by simpa using h
theorem digit {b : ℕ} (u : ℕ → ℕ) (hu : ∀ i, u i < b) (n p : ℕ) (h : p < n) : (∑ i ∈ Finset.range n, u i * b ^ i) / b ^ p % b = u p := by
  have b0 : 0 < b := (Nat.zero_le _).trans_lt (hu 0)
  induction p generalizing n u with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have : ∑ i ∈ Finset.range n, u (i + 1) * b ^ (i + 1) = b * ∑ i ∈ Finset.range n, u (i + 1) * b ^ i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (hu 0)]
  | succ p ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul]
    have : ∑ i ∈ Finset.range n, u (i + 1) * b ^ (i + 1) = b * ∑ i ∈ Finset.range n, u (i + 1) * b ^ i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Nat.mul_add_div b0, Nat.div_eq_of_lt (hu 0), add_zero]
    exact ih (fun i => u (i + 1)) (fun i => hu _) n (by omega)

theorem sum_list {R : Type*} [AddCommMonoid R] (P : List ℕ) (hP : P.Nodup) (n : ℕ) (hn : ∀ p ∈ P, p < n) (f : ℕ → R) :
    (P.map f).sum = ∑ i ∈ Finset.range n, if i ∈ P then f i else 0 := by
  rw [← List.sum_toFinset f hP, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => ⟨hn i h, h⟩, fun h => h.2⟩

theorem digit_list {b : ℕ} (P : List ℕ) (hP : P.Nodup) (v : ℕ → ℕ) (hv : ∀ i, v i < b) {p : ℕ} (h : p ∈ P) : (P.map fun p => v p * b ^ p).sum / b ^ p % b = v p := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ P, p < n := ⟨P.sum + 1, fun p hp => Nat.lt_succ_of_le (List.le_sum_of_mem hp)⟩
  rw [sum_list P hP n hn]
  have := digit (fun i => if i ∈ P then v i else 0) (fun i => by split_ifs; exacts [hv i, (Nat.zero_le _).trans_lt (hv 0)]) n p (hn p h)
  simpa only [h, ite_mul, zero_mul, ite_true] using this

/-- the coefficient at a slot -/
def col (L : List Tm) (p : ℕ) : ℤ := ev (fun t => if t.slot = p then 1 else 0) L
theorem col_le (L : List Tm) (p : ℕ) : |col L p| ≤ nrm L := by
  induction L with
  | nil => simp [col, nrm]
  | cons t L ih =>
    rw [col, ev_cons, nrm_cons, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp
theorem group {R : Type*} [CommRing R] (g : ℕ → R) (P : List ℕ) (hP : P.Nodup) (L : List Tm) (h : ∀ t ∈ L, t.slot ∈ P) :
    ev (fun t => g t.slot) L = (P.map fun p => (col L p : R) * g p).sum := by
  induction L with
  | nil => simp [col]
  | cons t L ih =>
    rw [ev_cons, ih fun u hu => h u (by simp [hu])]
    have e : (P.map fun p => (col (t :: L) p : R) * g p) = P.map fun p => (if t.slot = p then (t.c : R) * g p else 0) + (col L p : R) * g p := by
      refine List.map_congr_left fun p _ => ?_
      rw [col, ev_cons, ← col]; split_ifs <;> push_cast <;> ring
    rw [e, List.sum_map_add]; congr 1
    rw [← List.sum_toFinset _ hP, Finset.sum_ite_eq, ite_eq_left (by simpa using h t (by simp))]

theorem dg_eq (k h A : ℕ) (P : List ℕ) (o n : ℕ) (c : ℕ → ℕ → Bool) :
    dg k h A P o n c = c (o + (P.map fun p => (A / 2 ^ (512 * p) % B) / 2 ^ k * 2 ^ (512 * p)).sum) (n + (P.map fun p => dist ((A / 2 ^ (512 * p) % B) / 2 ^ k) h).sum) := by
  induction P generalizing o n with
  | nil => simp [dg]
  | cons p P ih =>
    have e1 (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
    have e2 (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
    have e3 (a b : ℕ) : Nat.mod a b = a % b := rfl
    simp only [dg, fN_eq, ih, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq, e1, e2, e3, add_assoc]
theorem off'_eq (h : ℕ) (P : List ℕ) : off' h P = (P.map fun p => h * 2 ^ (512 * p)).sum := by
  have e2 (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
  induction P with | nil => rfl | cons p P ih => simp only [off', ih, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq, e2]
theorem off_eq (P : List ℕ) : off P = off' H P := by induction P with | nil => rfl | cons p P ih => rw [off, off', ih]
theorem B_eq : B = 2 ^ 512 := by unfold B; rfl
theorem H_eq : H = 2 ^ 511 := by unfold H; rfl
theorem B_two : B = 2 * H := by rw [B_eq, H_eq, ← pow_succ']
theorem B_pow (p : ℕ) : 2 ^ (512 * p) = B ^ p := by rw [B_eq, pow_mul]
theorem pos_facts : ∀ j ≤ 5, (pos j).Nodup ∧ ∀ p ∈ pos j, p % 8 + p / 8 ≤ j := by decide
theorem pos_mem : ∀ j ≤ 5, ∀ b ≤ j, ∀ d ≤ j - b, b + 8 * d ∈ pos j := by
  intro j hj b hb d hd
  interval_cases j <;> interval_cases b <;> interval_cases d <;> decide
/-- the monomial of degree `j` at a slot -/
def mp (ξ : Fin 3 → ℝ) (j p : ℕ) : ℝ := ξ 0 ^ (j - p % 8 - p / 8) * ξ 1 ^ (p % 8) * ξ 2 ^ (p / 8)

theorem mp_le {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) (j p : ℕ) : |mp ξ j p| ≤ 1 := by
  simp only [mp, abs_mul, abs_pow]
  exact mul_le_one₀' (mul_le_one₀' (pow_le_one₀ (abs_nonneg _) (hξ 0)) (by positivity) (pow_le_one₀ (abs_nonneg _) (hξ 1))) (by positivity) (pow_le_one₀ (abs_nonneg _) (hξ 2))
theorem near (P : List ℕ) (f g : ℕ → ℝ) (h : ∀ p ∈ P, |f p - g p| ≤ 1) : |(P.map f).sum - (P.map g).sum| ≤ P.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have a := h p (by simp); have b := ih fun q hq => h q (by simp [hq])
    rw [show f p + (P.map f).sum - (g p + (P.map g).sum) = (f p - g p) + ((P.map f).sum - (P.map g).sum) by ring]
    exact (abs_add_le _ _).trans (by linarith)
theorem Lay.reread {j k N : ℕ} {A : ℤ} {x : ℝ} (hξ : ∀ i, |ξ i| ≤ 1) (hj : j ≤ 5) (hk : k ≤ 511) (h : Lay ξ j A N x) (hN : N < H) {c : ℕ → ℕ → Bool}
    (hc : dg k (2 ^ (511 - k)) (Int.toNat (Int.add A (Int.ofNat (off (pos j))))) (pos j) 0 0 c = true) :
    ∃ o n x', c o n = true ∧ Lay ξ j (Int.sub (Int.ofNat o) (Int.ofNat (off' (2 ^ (511 - k)) (pos j)))) n x' ∧ |x / 2 ^ k - x'| ≤ (pos j).length := by
  obtain ⟨L, hd, rfl, hn, rfl⟩ := h
  obtain ⟨nd, sm⟩ := pos_facts j hj
  have sl : ∀ t ∈ L, t.slot ∈ pos j := fun t ht => by have := hd t ht; simp only [Tm.deg, Tm.slot] at *; exact pos_mem j hj _ (by omega) _ (by omega)
  have cl (p : ℕ) : |col L p| < H := (col_le L p).trans_lt (by exact_mod_cast hn.trans_lt hN)
  set v : ℕ → ℕ := fun p => (col L p + H).toNat with hv
  have vz (p : ℕ) : (v p : ℤ) = col L p + H := Int.toNat_of_nonneg (by have := (abs_lt.1 (cl p)).1; linarith)
  have vB (p : ℕ) : v p < B := by have := (abs_lt.1 (cl p)).2; have := vz p; have := B_two; omega
  have eA : Int.toNat (Int.add (enc L) (Int.ofNat (off (pos j)))) = ((pos j).map fun p => v p * B ^ p).sum := by
    have : Int.add (enc L) (Int.ofNat (off (pos j))) = (((pos j).map fun p => v p * B ^ p).sum : ℕ) := by
      show enc L + ((off (pos j) : ℕ) : ℤ) = _
      rw [enc, group (fun p => (B : ℤ) ^ p) (pos j) nd L sl, off_eq, off'_eq]
      push_cast [List.map_map]
      rw [← List.sum_map_add]
      refine congrArg _ (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp, Int.cast_id]; push_cast [vz, B_pow]
      ring
    rw [this, Int.toNat_natCast]
  rw [eA, dg_eq] at hc
  set e : ℕ → ℕ := fun p => v p / 2 ^ k with he
  have e1 : ((pos j).map fun p => (((pos j).map fun p => v p * B ^ p).sum / 2 ^ (512 * p) % B) / 2 ^ k * 2 ^ (512 * p)) = (pos j).map fun p => e p * 2 ^ (512 * p) :=
    List.map_congr_left fun p hp => by rw [B_pow, digit_list _ nd v vB hp]
  have e2 : ((pos j).map fun p => dist ((((pos j).map fun p => v p * B ^ p).sum / 2 ^ (512 * p) % B) / 2 ^ k) (2 ^ (511 - k))) = (pos j).map fun p => dist (e p) (2 ^ (511 - k)) :=
    List.map_congr_left fun p hp => by rw [B_pow, digit_list _ nd v vB hp]
  rw [e1, e2, zero_add, zero_add] at hc
  set h0 := 2 ^ (511 - k) with hh
  have Hh : H = h0 * 2 ^ k := by rw [H_eq, hh, ← pow_add]; congr 1; omega
  refine ⟨_, _, ((pos j).map fun p => ((e p : ℝ) - h0) * mp ξ j p).sum, hc, ⟨(pos j).map fun p => ⟨(e p : ℤ) - h0, j - p % 8 - p / 8, p % 8, p / 8⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_map]; rintro _ ⟨p, hp, rfl⟩; have := sm p hp; simp only [Tm.deg]; omega
  · show _ = ((((pos j).map fun p => e p * 2 ^ (512 * p)).sum : ℕ) : ℤ) - ((off' h0 (pos j) : ℕ) : ℤ)
    rw [off'_eq, enc, ev, List.map_map, eq_sub_iff_add_eq]
    push_cast [List.map_map]
    rw [← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp, Tm.slot, Int.cast_id, Nat.mod_add_div]; push_cast
    rw [show (2 : ℤ) ^ (512 * p) = (B : ℤ) ^ p by exact_mod_cast B_pow p]; ring
  · rw [nrm, List.map_map]; refine le_of_eq (congrArg _ (List.map_congr_left fun p _ => ?_))
    simp only [Function.comp, dist, Nat.add_eq, Nat.sub_eq]; omega
  · rw [ev, List.map_map]; refine congrArg _ (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp, Tm.mo, mp]; push_cast; ring
  · have : ev (Tm.mo ξ) L = ((pos j).map fun p => (col L p : ℝ) * mp ξ j p).sum := by
      rw [← group (mp ξ j) (pos j) nd L sl]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      have := hd t ht; simp only [Tm.deg] at this; obtain ⟨-, h2⟩ := pos_facts j hj;
      have b8 : t.b < 8 := by omega
      simp only [Tm.mo, mp, Tm.slot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b8, Nat.add_mul_div_left _ _ (show 0 < 8 by norm_num), Nat.div_eq_of_lt b8, zero_add]
      rw [show j - t.b - t.d = t.a by omega]
    rw [this, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine near _ _ _ fun p hp => ?_
    have P : (0 : ℝ) < 2 ^ k := by positivity
    have v1 : e p * 2 ^ k ≤ v p := Nat.div_mul_le_self _ _
    have v2 : v p < (e p + 1) * 2 ^ k := fl_lt _ _
    have v3 : (v p : ℝ) = col L p + h0 * 2 ^ k := by have := vz p; rw [Hh] at this; exact_mod_cast this
    have v1' : (e p : ℝ) * 2 ^ k ≤ v p := by exact_mod_cast v1
    have v2' : (v p : ℝ) < (e p + 1) * 2 ^ k := by exact_mod_cast v2
    rw [show (col L p : ℝ) * mp ξ j p * (2 ^ k)⁻¹ - ((e p : ℝ) - h0) * mp ξ j p = ((col L p : ℝ) / 2 ^ k - (e p - h0)) * mp ξ j p by ring, abs_mul]
    refine mul_le_one₀' ?_ (abs_nonneg _) (mp_le hξ j p)
    rw [show (col L p : ℝ) = v p - h0 * 2 ^ k by linarith, sub_div, mul_div_cancel_right₀ _ P.ne', abs_le]
    have w1 : (e p : ℝ) ≤ v p / 2 ^ k := (le_div_iff₀ P).2 v1'
    have w2 : (v p : ℝ) / 2 ^ k < e p + 1 := (div_lt_iff₀ P).2 v2'
    constructor <;> linarith

/-- number of slots of `m` parts from degree `j` on -/
def cnt : ℕ → ℕ → ℕ | _, 0 => 0 | j, m + 1 => (pos j).length + cnt (j + 1) m
theorem nl_ok (hξ : ∀ i, |ξ i| ≤ 1) {k : ℕ} (hk : k ≤ 511) {j a n l} (h : Rep ξ j a n l) (hj : j + a.length ≤ 6) {c : List ℤ → List ℕ → Bool} (hc : nl k j a n c = true) :
    ∃ a' n' l', c a' n' = true ∧ Rep ξ j a' n' l' ∧ |l.sum / 2 ^ k - l'.sum| ≤ cnt j a.length ∧ a'.length = a.length := by
  induction h generalizing c with
  | nil => exact ⟨[], [], [], by simpa [nl] using hc, .nil _, by simp [cnt], rfl⟩
  | @cons j A N x a n l u t ih =>
    rw [nl, fN_eq] at hc
    simp only [List.length_cons] at hj
    by_cases hN : N < H
    · rw [show Nat.ble (Nat.succ N) H = true from ble_t hN, Bool.cond_true] at hc
      obtain ⟨o, m, x', g, u', e⟩ := u.reread hξ (by omega) hk hN hc
      rw [fZ_eq] at g
      obtain ⟨a', n', l', g', t', e', le⟩ := ih (by omega) g
      refine ⟨_, _, _, g', .cons u' t', ?_, by simp [le]⟩
      rw [List.sum_cons, List.sum_cons, List.length_cons, cnt, Nat.cast_add, show (x + l.sum) / 2 ^ k - (x' + l'.sum) = (x / 2 ^ k - x') + (l.sum / 2 ^ k - l'.sum) by ring]
      exact (abs_add_le _ _).trans (add_le_add e e')
    · rw [show Nat.ble (Nat.succ N) H = false from Bool.eq_false_iff.2 fun h => hN (ble_f h), Bool.cond_false] at hc
      exact absurd hc (by simp)
theorem cnt_le : ∀ m ≤ 6, cnt 0 m ≤ 56 := by decide

/-- **Re-reading and rounding a model.** -/
theorem norm_ok (hξ : ∀ i, |ξ i| ≤ 1) {k : ℕ} (hk : k ≤ 511) {s f : ℝ} {p : Mo} (h : Sem ξ s p f) {c : Mo → Bool} (hc : norm k p c = true) :
    ∃ q, c q = true ∧ Sem ξ (s / 2 ^ k) q f ∧ q.a.length = p.a.length := by
  obtain ⟨l, u, e⟩ := h
  rw [norm] at hc
  by_cases hN : p.a.length ≤ 6
  · rw [show Nat.ble p.a.length 6 = true from ble_t hN, Bool.cond_true] at hc
    obtain ⟨a', n', l', g, t, d, le⟩ := nl_ok hξ hk u (by omega) hc
    rw [fN_eq] at g
    refine ⟨_, g, ⟨l', t, ?_⟩, le⟩
    have P : (0 : ℝ) < 2 ^ k := by positivity
    have c1 : (cnt 0 p.a.length : ℝ) ≤ 56 := by exact_mod_cast cnt_le _ hN
    have c2 : (p.r : ℝ) / 2 ^ k ≤ (Nat.shiftRight p.r k : ℕ) + 1 := by
      rw [show Nat.shiftRight p.r k = p.r / 2 ^ k from Nat.shiftRight_eq_div_pow _ _, div_le_iff₀ P]
      exact_mod_cast (fl_lt p.r k).le
    have c3 : |(s * f - l.sum) / 2 ^ k| ≤ p.r / 2 ^ k := by rw [abs_div, abs_of_pos P]; gcongr
    rw [show s / 2 ^ k * f - l'.sum = (s * f - l.sum) / 2 ^ k + (l.sum / 2 ^ k - l'.sum) by ring, Nat.cast_add]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith
  · rw [show Nat.ble p.a.length 6 = false from Bool.eq_false_iff.2 fun h => hN (ble_f h), Bool.cond_false] at hc
    exact absurd hc (by simp)

theorem lmZ_len (a b : List ℤ) : (lmZ a b).length = min a.length b.length := by
  have A : ∀ a b : List ℤ, (addZ a b).length = min a.length b.length := fun a => by
    induction a with | nil => intro b; simp [addZ] | cons x a ih => intro b; cases b with | nil => simp [addZ] | cons y b => simp only [addZ, List.length_cons, ih]; omega
  have M : ∀ (t : ℤ) (a : List ℤ), (smZ t a).length = a.length := fun t a => by induction a <;> simp_all [smZ]
  induction a with
  | nil => cases b <;> simp [lmZ]
  | cons x a ih => cases b with | nil => simp [lmZ] | cons y b => simp only [lmZ, List.length_cons, A, M, ih]; omega
theorem addZ_length (a b : List ℤ) : (addZ a b).length = min a.length b.length := by
  induction a generalizing b with | nil => simp [addZ] | cons x a ih => cases b with | nil => simp [addZ] | cons y b => simp only [addZ, List.length_cons, ih]; omega
theorem smZ_length (t : ℤ) (a : List ℤ) : (smZ t a).length = a.length := by induction a <;> simp_all [smZ]

/-- the polynomial with the coefficients `co` -/
def poly (co : List ℤ) (y : ℝ) : ℝ := match co with | [] => 0 | t :: co => t + y * poly co y
theorem poly_le (co : List ℤ) {y : ℝ} {q : ℕ} (h : |y| ≤ q) : |poly co y| ≤ (maj q (co.map Int.natAbs) : ℕ) := by
  induction co with
  | nil => simp [poly, maj]
  | cons t co ih =>
    simp only [poly, List.map_cons, maj, Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]; gcongr
theorem poly_near (co : List ℤ) {y z : ℝ} {q Q : ℕ} (h : |y| ≤ q) (hz : |z| ≤ Q) (d : |z - y| ≤ Q - q) :
    |poly co z - poly co y| ≤ (maj Q (co.map Int.natAbs) : ℕ) - (maj q (co.map Int.natAbs) : ℕ) := by
  induction co with
  | nil => simp [poly, maj]
  | cons t co ih =>
    have p := poly_le co hz
    simp only [poly, List.map_cons, maj, Nat.cast_add, Nat.cast_mul]
    rw [show (t : ℝ) + z * poly co z - (t + y * poly co y) = (z - y) * poly co z + y * (poly co z - poly co y) by ring]
    have a := abs_add_le ((z - y) * poly co z) (y * (poly co z - poly co y))
    rw [abs_mul, abs_mul] at a
    have b := mul_le_mul d p (abs_nonneg _) ((abs_nonneg _).trans d)
    have c := mul_le_mul h ih (abs_nonneg _) (by positivity)
    linarith

theorem serC_ok (hξ : ∀ i, |ξ i| ≤ 1) {x n ys} (hx : Rep ξ 1 x n ys) (co : List ℤ) {i px pn ps} (hp : Rep ξ i px pn ps) {c : List ℤ → List ℕ → Bool}
    (hc : serC x n co px pn c = true) :
    ∃ A M zs, c A M = true ∧ Rep ξ i A M zs ∧ |poly co ys.sum * ps.sum - zs.sum| + (M.sum : ℕ) ≤ (maj n.sum (co.map Int.natAbs) : ℕ) * (pn.sum : ℕ) ∧
      (co.length = px.length → px.length ≤ x.length + 1 → A.length = px.length) := by
  induction co generalizing i px pn ps c with
  | nil => exact ⟨[], [], [], hc, .nil _, by simp [poly, maj], fun h _ => h⟩
  | cons t co ih =>
    simp only [serC, fZs_eq, fNs_eq] at hc
    have hq : Rep ξ (i + 1) (lmZ px.dropLast x) (lmN pn.dropLast n) (lmR ps.dropLast ys) := hp.dropLast.mul hx
    obtain ⟨A, M, zs, g, r, e, le⟩ := ih hq hc
    obtain ⟨b1, -⟩ := Bd.add ((hp.sm t).bd hξ) ((Rep.cons (Lay.zero i) r).bd hξ)
    refine ⟨_, _, _, g, (hp.sm t).add (.cons (Lay.zero i) r), ?_, fun h1 h2 => ?_⟩
    · have d : |ps.sum * ys.sum - (lmR ps.dropLast ys).sum| + ((lmN pn.dropLast n).sum : ℕ) ≤ (pn.sum : ℕ) * (n.sum : ℕ) := by
        have a := (Bd.mul (hp.dropLast.bd hξ) (hx.bd hξ)).1
        have b := (hp.bd hξ).take (ps.length - 1)
        have k : pn.length = ps.length := hp.len.1.trans hp.len.2.symm
        rw [← List.dropLast_eq_take] at b
        have s : (pn.sum : ℝ) = (pn.dropLast.sum : ℕ) + ((pn.drop (ps.length - 1)).sum : ℕ) := by
          rw [← Nat.cast_add, List.dropLast_eq_take, k, List.sum_take_add_sum_drop]
        have y := (hx.bd hξ).sum
        rw [s, show ps.sum * ys.sum - (lmR ps.dropLast ys).sum = (ps.dropLast.sum * ys.sum - (lmR ps.dropLast ys).sum) + (ps.sum - ps.dropLast.sum) * ys.sum by ring]
        have a1 := abs_add_le (ps.dropLast.sum * ys.sum - (lmR ps.dropLast ys).sum) ((ps.sum - ps.dropLast.sum) * ys.sum)
        rw [abs_mul (ps.sum - ps.dropLast.sum)] at a1
        have a2 := mul_le_mul b y (abs_nonneg _) (by positivity)
        linarith
      have m := poly_le co (hx.bd hξ).sum
      rw [smR_sum, smN_sum, List.sum_cons, List.sum_cons, zero_add, zero_add] at b1
      simp only [poly, List.map_cons, maj]
      push_cast only [Nat.cast_add, Nat.cast_mul] at b1 ⊢
      set P := poly co ys.sum; set mj : ℝ := ((maj n.sum (co.map Int.natAbs) : ℕ) : ℝ)
      set Z := (addR (smR (t : ℝ) ps) (0 :: zs)).sum; set q := (lmR ps.dropLast ys).sum
      have a1 := abs_add_le (t * ps.sum + zs.sum - Z) (P * q - zs.sum)
      have a2 := abs_add_le (t * ps.sum + zs.sum - Z + (P * q - zs.sum)) (P * (ps.sum * ys.sum - q))
      rw [abs_mul P] at a2
      have a3 := mul_le_mul_of_nonneg_right m (abs_nonneg (ps.sum * ys.sum - q))
      have m0 : 0 ≤ mj := (abs_nonneg _).trans m
      have a4 := mul_le_mul_of_nonneg_left d m0
      rw [show (t + ys.sum * P) * ps.sum - Z = t * ps.sum + zs.sum - Z + (P * q - zs.sum) + P * (ps.sum * ys.sum - q) by ring]
      linarith
    · have := lmZ_len px.dropLast x
      simp only [List.length_dropLast, List.length_cons] at this h1
      rw [addZ_length, smZ_length, List.length_cons, le (by omega) (by omega)]; omega

theorem zero_rep {j x n l} (h : Rep ξ j x n l) : ∃ l', Rep ξ j (zZ x) (zN x) l' ∧ l'.sum = 0 ∧ (zN x).sum = 0 ∧ (zZ x).length = x.length := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | cons _ _ ih => obtain ⟨l', a, b, c, d⟩ := ih; exact ⟨0 :: l', .cons (Lay.zero _) a, by simp [b], by simp [zN, c], by simp [zZ, d]⟩
theorem ceil_le {a b : ℕ} (h : 0 < b) : (a : ℝ) / b ≤ ceilDiv' a b := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  have : a ≤ ceilDiv' a b * b := by
    unfold ceilDiv'; have := Nat.lt_div_mul_add (a := a + b - 1) h; omega
  exact_mod_cast this

/-- **The series of a model.** -/
theorem ser_ok (hξ : ∀ i, |ξ i| ≤ 1) {k : ℕ} (hk : k ≤ 511) {σ f : ℝ} {p : Mo} (h : Sem ξ σ p f) {co : List ℤ} (hl : co.length = p.a.length) {lead cc c0 : ℕ} {u g : ℝ} {c : Mo → Bool}
    (hc : ser k co (co.map Int.natAbs) lead cc c0 p c = true)
    (hG : ∀ z Q : ℝ, |z| ≤ Q → Q < s → cc * σ / 2 ^ k * f = s + z → |u * g - poly co z| ≤ lead * Q ^ co.length / (s - Q)) :
    ∃ q, c q = true ∧ Sem ξ (c0 * u) q g ∧ q.a.length = p.a.length ∧ 0 < cc * σ / 2 ^ k * f := by
  rw [ser] at hc
  have h1 : Sem ξ (cc * σ) (p.sm (Int.ofNat cc) 0) f := by
    have := h.sm hξ (u := cc) (ρ := 1) (t := Int.ofNat cc) (e := 0) (by simp); rwa [one_mul] at this
  obtain ⟨m, hm, ⟨l, a, b⟩, le⟩ := norm_ok hξ hk h1 hc
  have le2 : m.a.length = p.a.length := by rw [le]; simp [Mo.sm, smZ_length]
  obtain ⟨ma, mn, mr⟩ := m
  dsimp only at hm a b le2
  cases a with
  | nil => simp at hm
  | @cons _ A N x0 x n ys u0 t =>
    simp only [fN_eq] at hm
    obtain rfl := u0.const
    set e := mr + (Int.sub A (Int.ofNat s)).natAbs with he
    set Q := sumN n + e with hQ
    by_cases hs : Q < s
    · rw [show Nat.ble (Nat.succ Q) s = true from ble_t hs, Bool.cond_true] at hm
      obtain ⟨l0, z1, z2, z3, z4⟩ := zero_rep t
      obtain ⟨X, M, zs, g1, r1, e1, le1⟩ := serC_ok hξ t co (.cons Lay.one z1) hm
      rw [fM_eq] at g1
      have q1 : |ys.sum| ≤ (n.sum : ℕ) := (t.bd hξ).sum
      rw [List.sum_cons, List.sum_cons, z2, z3, add_zero, add_zero, Nat.cast_one, mul_one, mul_one] at e1
      set z := cc * σ / 2 ^ k * f - s with hz
      have ee : (e : ℝ) = mr + |(A : ℝ) - s| := by
        rw [he, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; congr 2; show ((A - (s : ℕ) : ℤ) : ℝ) = _; push_cast; ring
      have dz : |z - ys.sum| ≤ e := by
        rw [ee, show z - ys.sum = (cc * σ / 2 ^ k * f - ((A : ℝ) :: ys).sum) + (A - s) by rw [List.sum_cons, hz]; ring]
        exact (abs_add_le _ _).trans (add_le_add b le_rfl)
      have Qe : (Q : ℝ) = (n.sum : ℕ) + e := by rw [hQ, sumN_eq, Nat.cast_add]
      have zQ : |z| ≤ Q := by rw [Qe, show z = ys.sum + (z - ys.sum) by ring]; exact (abs_add_le _ _).trans (add_le_add q1 dz)
      have p1 := poly_near co q1 zQ (by rw [Qe, add_sub_cancel_left]; exact dz)
      have p2 := hG z Q zQ (by exact_mod_cast hs) (by rw [hz]; ring)
      have p3 := ceil_le (a := lead * Q ^ (co.map Int.natAbs).length) (b := s - Q) (by omega)
      rw [Nat.cast_sub hs.le, Nat.cast_mul, Nat.cast_pow, List.length_map] at p3
      have p4 : M.sum ≤ maj Q (co.map Int.natAbs) := by
        have := abs_nonneg (poly co ys.sum - zs.sum); have := (abs_nonneg _).trans p1
        exact_mod_cast (show ((M.sum : ℕ) : ℝ) ≤ (maj Q (co.map Int.natAbs) : ℕ) by linarith)
      have S : Sem ξ u ⟨X, M, maj Q (co.map Int.natAbs) - sumN M + ceilDiv' (lead * Q ^ (co.map Int.natAbs).length) (s - Q)⟩ g := by
        refine ⟨zs, r1, ?_⟩
        dsimp only
        rw [sumN_eq, Nat.cast_add, Nat.cast_sub p4, List.length_map]
        rw [show u * g - zs.sum = (u * g - poly co z) + (poly co z - poly co ys.sum) + (poly co ys.sum - zs.sum) by ring]
        have a1 := abs_add_le (u * g - poly co z + (poly co z - poly co ys.sum)) (poly co ys.sum - zs.sum)
        have a2 := abs_add_le (u * g - poly co z) (poly co z - poly co ys.sum)
        linarith
      refine ⟨_, g1, ?_, ?_, ?_⟩
      · have := S.sm hξ (u := c0) (ρ := 1) (t := Int.ofNat c0) (e := 0) (by simp); rwa [one_mul] at this
      · simp only [List.length_cons] at le1 le2 z4
        rw [Mo.sm]; simp only [smZ_length]; rw [le1 (by simp only [List.length_cons, z4]; omega) (by simp only [List.length_cons, z4]; omega)]; simp only [List.length_cons, z4]; omega
      · have := (abs_le.1 zQ).1; have : (Q : ℝ) < s := by exact_mod_cast hs
        linarith
    · rw [show Nat.ble (Nat.succ Q) s = false from Bool.eq_false_iff.2 fun h => hs (ble_f h), Bool.cond_false] at hm
      exact absurd hm (by simp)

/-- square root series, degree three -/
theorem root3 {t : ℝ} (h0 : 0 < t) (h : |t ^ 2 - 1| < 1) : |16 / t - (16 - 8 * (t ^ 2 - 1) + 6 * (t ^ 2 - 1) ^ 2 - 5 * (t ^ 2 - 1) ^ 3)| ≤ 5 * (|t ^ 2 - 1| ^ 4 / (1 - |t ^ 2 - 1|)) := by
  have e : 16 / t - (16 - 8 * (t ^ 2 - 1) + 6 * (t ^ 2 - 1) ^ 2 - 5 * (t ^ 2 - 1) ^ 3) = (t - 1) ^ 4 * (5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) / t := by field_simp; ring
  have p : 0 < 1 - |t ^ 2 - 1| := by linarith
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg (Even.pow_nonneg (by decide) _) (by positivity)) h0.le), ← mul_div_assoc, div_le_div_iff₀ h0 p, Even.pow_abs (by decide), show (t ^ 2 - 1) ^ 4 = (t - 1) ^ 4 * (t + 1) ^ 4 by ring]
  have k : (5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) * (1 - |t ^ 2 - 1|) ≤ 5 * (t + 1) ^ 4 * t := by
    rcases le_total t 1 with u | u
    · rw [abs_of_nonpos (by nlinarith)]
      have : 0 ≤ t * (t ^ 2 + 4 * t + 5) := by positivity
      nlinarith
    · have : 1 - |t ^ 2 - 1| ≤ 1 := by linarith [abs_nonneg (t ^ 2 - 1)]
      have a : (5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) * (1 - |t ^ 2 - 1|) ≤ 5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16 := mul_le_of_le_one_right (by positivity) this
      have b1 : t ≤ t ^ 2 := by nlinarith
      have b2 : t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
      have b3 : t ^ 3 ≤ t ^ 4 := by nlinarith [pow_pos h0 3]
      have b4 : t ^ 4 ≤ t ^ 5 := by nlinarith [pow_pos h0 4]
      nlinarith
  calc _ = (t - 1) ^ 4 * ((5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) * (1 - |t ^ 2 - 1|)) := by ring
    _ ≤ (t - 1) ^ 4 * (5 * (t + 1) ^ 4 * t) := by gcongr
    _ = _ := by ring
/-- square root series, degree five -/
theorem root5 {t : ℝ} (h0 : 0 < t) (h : |t ^ 2 - 1| < 1) : |256 / t - (256 - 128 * (t ^ 2 - 1) + 96 * (t ^ 2 - 1) ^ 2 - 80 * (t ^ 2 - 1) ^ 3 + 70 * (t ^ 2 - 1) ^ 4 - 63 * (t ^ 2 - 1) ^ 5)| ≤
    64 * (|t ^ 2 - 1| ^ 6 / (1 - |t ^ 2 - 1|)) := by
  have e : 256 / t - (256 - 128 * (t ^ 2 - 1) + 96 * (t ^ 2 - 1) ^ 2 - 80 * (t ^ 2 - 1) ^ 3 + 70 * (t ^ 2 - 1) ^ 4 - 63 * (t ^ 2 - 1) ^ 5) = (t - 1) ^ 6 * (63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256) / t := by field_simp; ring
  have p : 0 < 1 - |t ^ 2 - 1| := by linarith
  rw [e, abs_of_nonneg (div_nonneg (mul_nonneg (Even.pow_nonneg (by decide) _) (by positivity)) h0.le), ← mul_div_assoc, div_le_div_iff₀ h0 p, Even.pow_abs (by decide), show (t ^ 2 - 1) ^ 6 = (t - 1) ^ 6 * (t + 1) ^ 6 by ring]
  have k : (63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256) * (1 - |t ^ 2 - 1|) ≤ 64 * (t + 1) ^ 6 * t := by
    rcases le_total t 1 with u | u
    · rw [abs_of_nonpos (by nlinarith)]
      have : 0 ≤ t * (64 * (t + 1) ^ 6 - t * (63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256)) := by
        refine mul_nonneg h0.le ?_
        rw [show 64 * (t + 1) ^ 6 - t * (63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256) = t ^ 6 + 6 * t ^ 5 + 22 * t ^ 4 + 62 * t ^ 3 + 117 * t ^ 2 + 128 * t + 64 by ring]; positivity
      nlinarith
    · have : 1 - |t ^ 2 - 1| ≤ 1 := by linarith [abs_nonneg (t ^ 2 - 1)]
      have a := mul_le_of_le_one_right (show 0 ≤ 63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256 by positivity) this
      obtain ⟨x, rfl⟩ : ∃ x, t = 1 + x := ⟨t - 1, by ring⟩
      have x0 : 0 ≤ x := by linarith
      refine a.trans (sub_nonneg.1 ?_)
      ring_nf; positivity
  calc _ = (t - 1) ^ 6 * ((63 * t ^ 5 + 378 * t ^ 4 + 938 * t ^ 3 + 1218 * t ^ 2 + 843 * t + 256) * (1 - |t ^ 2 - 1|)) := by ring
    _ ≤ (t - 1) ^ 6 * (64 * (t + 1) ^ 6 * t) := by gcongr
    _ = _ := by ring

theorem newton_ok (X n x : ℕ) (c : ℕ → Bool) (h : newton X n x c = true) : ∃ q, c q = true := by
  induction n generalizing x with | zero => exact ⟨x, h⟩ | succ n ih => rw [newton, fN_eq] at h; exact ih _ h
theorem s_eq : (s : ℝ) = 2 ^ 40 := by norm_num [s]
theorem pow_mono {z Q S : ℝ} (n : ℕ) (h : |z| ≤ Q) (hQ : Q < S) : |z| ^ n / (S - |z|) ≤ Q ^ n / (S - Q) := by
  have := abs_nonneg z; have : 0 < S - Q := by linarith
  have : 0 ≤ Q := by linarith
  gcongr

theorem Sem.cg {s f s' f' p} (h : Sem ξ s p f) (e : s * f = s' * f') : Sem ξ s' p f' := by rwa [Sem, ← e]

theorem inv_real {S z Q : ℝ} (n : ℕ) (h : |z| ≤ Q) (hQ : Q < S) {P : ℝ} (e : P * (S + z) = S ^ n - z ^ n ∨ P * (S + z) = S ^ n + z ^ n) : |S ^ n / (S + z) - P| ≤ 1 * Q ^ n / (S - Q) := by
  have a := abs_le.1 (le_refl |z|)
  have p : 0 < S + z := by linarith
  have p2 : 0 < S - |z| := by linarith
  have : |S ^ n / (S + z) - P| = |z| ^ n / (S + z) := by
    rcases e with e | e
    · rw [show S ^ n / (S + z) - P = z ^ n / (S + z) by rw [eq_div_iff p.ne', sub_mul, div_mul_cancel₀ _ p.ne', e]; ring, abs_div, abs_of_pos p, abs_pow]
    · rw [show S ^ n / (S + z) - P = -(z ^ n / (S + z)) by rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← add_div, sub_eq_zero, div_eq_iff p.ne', e], abs_neg, abs_div, abs_of_pos p, abs_pow]
  rw [this, one_mul]
  refine le_trans ?_ (pow_mono n h hQ)
  gcongr; linarith

theorem beq0 {q : ℕ} (h : q ≠ 0) : Nat.beq q 0 = false := by cases q with | zero => exact absurd rfl h | succ n => rfl
theorem inv_ok (hξ : ∀ i, |ξ i| ≤ 1) {D e : ℕ} (hD : D = 3 ∨ D = 5) (he : e ≤ 511) {f : ℝ} {p : Mo} (h : Sem ξ (2 ^ e) p f) (hl : p.a.length = D + 1) {c : Mo → Bool} (hc : inv D e p c = true) :
    ∃ q, c q = true ∧ Sem ξ (2 ^ (40 * (D + 1))) q (1 / f) ∧ q.a.length = D + 1 ∧ 0 < f := by
  rw [inv, fN_eq] at hc
  generalize 2 ^ (e + 40) / (hd p.a).toNat = q at hc
  by_cases hq : q = 0
  · subst hq; exact absurd hc (by simp)
  rw [beq0 hq, Bool.cond_false, fZs_eq, fNs_eq] at hc
  have q0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have E : (2 : ℝ) ^ e ≠ 0 := by positivity
  obtain ⟨r, a, b, d, w⟩ := ser_ok hξ he h (by rcases hD with rfl | rfl <;> simp [invC, hl]) (u := (2 ^ 40) ^ (D + 1) / q) (g := 1 / f) hc fun z Q hz hQ k => by
    rw [mul_div_assoc, div_self E, mul_one, s_eq] at k
    rw [s_eq] at hQ ⊢
    rw [show ((2 : ℝ) ^ 40) ^ (D + 1) / q * (1 / f) = (2 ^ 40) ^ (D + 1) / (2 ^ 40 + z) by rw [← k, div_mul_div_comm, mul_one], Nat.cast_one]
    rcases hD with rfl | rfl
    · refine inv_real 4 hz hQ (.inl ?_)
      simp only [invC, poly, Nat.beq, Bool.cond_true]; push_cast; ring
    · refine inv_real 6 hz hQ (.inl ?_)
      simp only [invC, poly, Nat.beq, Bool.cond_false]; push_cast; ring
  refine ⟨r, a, b.cg ?_, by rw [d, hl], ?_⟩
  · rw [mul_div_cancel₀ _ q0.ne', ← pow_mul]
  · rw [mul_div_assoc, div_self E, mul_one] at w; exact pos_of_mul_pos_right w q0.le |> fun h => h

theorem isq_ok (hξ : ∀ i, |ξ i| ≤ 1) {D e lg : ℕ} (hD : D = 3 ∧ lg = 4 ∨ D = 5 ∧ lg = 8) (he : e + 40 ≤ 511) {f : ℝ} {p : Mo} (h : Sem ξ (2 ^ e) p f) (hl : p.a.length = D + 1) {c : Mo → Bool} (hc : isq D e p c = true) :
    ∃ q, c q = true ∧ Sem ξ (2 ^ (40 * (D + 1) + lg)) q (1 / √f) ∧ q.a.length = D + 1 ∧ 0 < f := by
  rw [isq, fN_eq] at hc
  obtain ⟨q, hc⟩ := newton_ok _ _ _ _ hc
  by_cases hq : q = 0
  · subst hq; exact absurd hc (by simp)
  rw [beq0 hq, Bool.cond_false, fN_eq, fZs_eq, fNs_eq] at hc
  have q0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have E : (2 : ℝ) ^ e ≠ 0 := by positivity
  have F : ((q * q : ℕ) : ℝ) * 2 ^ e / 2 ^ (e + 40) * f = q ^ 2 * f / 2 ^ 40 := by push_cast; rw [pow_add]; field_simp
  obtain ⟨r, a, b, d, w⟩ := ser_ok hξ he h (by rcases hD with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [isqC, hl]) (u := 2 ^ lg * (2 ^ 40) ^ (D + 1) / q) (g := 1 / √f) hc fun z Q hz hQ k => by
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
    have U (n : ℕ) (m : ℝ) : m * S ^ (n + 1) / q * (1 / √f) = S ^ n * (m / t) := by have := (Real.sqrt_pos.2 fp).ne'; rw [ht]; field_simp; ring
    rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [U 3]
      have P : poly (isqC 3) z = S ^ 3 * (16 - 8 * (t ^ 2 - 1) + 6 * (t ^ 2 - 1) ^ 2 - 5 * (t ^ 2 - 1) ^ 3) := by
        rw [zt, hS]; simp only [isqC, poly, Nat.beq, Bool.cond_true]; push_cast; ring
      rw [P, ← mul_sub, abs_mul, abs_of_pos (by positivity), show (2 : ℝ) ^ 4 = 16 by norm_num]
      refine (mul_le_mul_of_nonneg_left (root3 t0 t1) (by positivity)).trans ?_
      have := pow_mono 4 hz hQ
      rw [az, show S ^ 3 * (5 * ((|z| / S) ^ 4 / (1 - |z| / S))) = 5 * (|z| ^ 4 / (S - |z|)) by rw [show 1 - |z| / S = (S - |z|) / S by field_simp]; field_simp]
      simp only [isqC, Nat.beq, Bool.cond_true, List.length_cons, List.length_nil]; push_cast; rw [mul_div_assoc]; linarith
    · rw [U 5]
      have P : poly (isqC 5) z = S ^ 5 * (256 - 128 * (t ^ 2 - 1) + 96 * (t ^ 2 - 1) ^ 2 - 80 * (t ^ 2 - 1) ^ 3 + 70 * (t ^ 2 - 1) ^ 4 - 63 * (t ^ 2 - 1) ^ 5) := by
        rw [zt, hS]; simp only [isqC, poly, Nat.beq, Bool.cond_false]; push_cast; ring
      rw [P, ← mul_sub, abs_mul, abs_of_pos (by positivity), show (2 : ℝ) ^ 8 = 256 by norm_num]
      refine (mul_le_mul_of_nonneg_left (root5 t0 t1) (by positivity)).trans ?_
      have := pow_mono 6 hz hQ
      rw [az, show S ^ 5 * (64 * ((|z| / S) ^ 6 / (1 - |z| / S))) = 64 * (|z| ^ 6 / (S - |z|)) by rw [show 1 - |z| / S = (S - |z|) / S by field_simp]; field_simp]
      simp only [isqC, Nat.beq, Bool.cond_false, List.length_cons, List.length_nil]; push_cast; rw [mul_div_assoc]; linarith
  refine ⟨r, a, b.cg ?_, by rw [d, hl], ?_⟩
  · rw [mul_div_cancel₀ _ q0.ne', pow_add _ (40 * (D + 1)), pow_mul]; ring
  · rw [F] at w; by_contra n; rw [not_lt] at n
    have : (q : ℝ) ^ 2 * f / 2 ^ 40 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) n) (by positivity)
    linarith

def dot : List ℝ → List ℝ → ℝ | x :: a, y :: b => x * y + dot a b | _, _ => 0
/-- integers of scale `2^40` with error three: the weights of the rule are known to `8·10⁻¹¹` -/
def Nr (t : List ℤ) (ρ : List ℝ) : Prop := List.Forall₂ (fun (t : ℤ) (ρ : ℝ) => |2 ^ 40 * ρ - t| ≤ 3) t ρ
def Ms (ξ : Fin 3 → ℝ) (p : List Mo) (f : List ℝ) : Prop := List.Forall₂ (fun p f => Sem ξ (2 ^ 40) p f ∧ p.a.length = 4) p f
theorem add_len {p q : Mo} (h : p.a.length = 4) (h' : q.a.length = 4) : (p.add q).a.length = 4 := by rw [Mo.add]; simp [addZ_length, h, h']
theorem sm_len {p : Mo} (t : ℤ) (e : ℕ) : (p.sm t e).a.length = p.a.length := by rw [Mo.sm]; simp [smZ_length]
theorem mul_len {p q : Mo} (h : p.a.length = 4) (h' : q.a.length = 4) : (p.mul q).a.length = 4 := by rw [Mo.mul]; simp [lmZ_len, h, h']
theorem lin_ok (hξ : ∀ i, |ξ i| ≤ 1) {t ρ p f} (ht : Nr t ρ) (hp : Ms ξ p f) {q : Mo} {g : ℝ} (hq : Sem ξ (2 ^ 80) q g) (hl : q.a.length = 4) :
    Sem ξ (2 ^ 80) (lin t p q) (g + dot ρ f) ∧ (lin t p q).a.length = 4 := by
  induction ht generalizing p f q g with
  | nil => simpa [lin, dot] using ⟨hq, hl⟩
  | @cons t ρ ts ρs a _ ih => cases hp with
    | nil => simpa [lin, dot] using ⟨hq, hl⟩
    | @cons p f ps fs b bs =>
      have k : Sem ξ (2 ^ 80) (p.sm t 3) (ρ * f) := by
        have := b.1.sm hξ (e := 3) (by simpa using a); rwa [← pow_add] at this
      have := ih bs (hq.add k (by rw [hl, sm_len, b.2])) (add_len hl (by rw [sm_len, b.2]))
      rwa [add_assoc] at this
theorem zM_ok (S : ℝ) : Sem ξ S zM 0 ∧ zM.a.length = 4 :=
  ⟨⟨[0, 0, 0, 0], .cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.cons (Lay.zero _) (.nil _)))), by simp [zM]⟩, rfl⟩

structure Nv where
  w : List ℝ
  x : List ℝ
  g : ℝ
def Nd.ok (d : Nd) (v : Nv) : Prop := Nr d.w v.w ∧ Nr d.x v.x ∧ |2 ^ 40 * v.g - d.g| ≤ 3

/-- the summand of a trapezoid node -/
noncomputable def trVal (W X C : List ℝ) (b : ℝ) (v : Nv) : ℝ := (v.g * (b * (1 / dot v.w C)) + dot v.x X) * (1 / √(dot v.w W))
/-- the summand of a triangle node -/
noncomputable def tgVal (W X : List ℝ) (v : Nv) : ℝ := dot v.x X * (1 / √(dot v.w W))

/-- **One row of trapezoid nodes.** -/
theorem trRow_ok (hξ : ∀ i, |ξ i| ≤ 1) {Wm Xm Cm : List Mo} {bm : Mo} {W X C : List ℝ} {b : ℝ} (hW : Ms ξ Wm W) (hX : Ms ξ Xm X) (hC : Ms ξ Cm C) (hb : Sem ξ (2 ^ 40) bm b) (lb : bm.a.length = 4)
    {nd nv} (hn : List.Forall₂ Nd.ok nd nv) {acc : Mo} {a : ℝ} (ha : Sem ξ (2 ^ 220) acc a) (la : acc.a.length = 4) {c : Mo → Bool} (hc : trRow Wm Xm Cm bm nd acc c = true) :
    ∃ q, c q = true ∧ q.a.length = 4 ∧ Sem ξ (2 ^ 220) q (a + (nv.map (trVal W X C b)).sum) ∧ ∀ v ∈ nv, 0 < dot v.w C ∧ 0 < dot v.w W := by
  induction hn generalizing acc a c with
  | nil => exact ⟨acc, hc, la, by simpa using ha, by simp⟩
  | @cons d v nd nv h _ ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [trRow, fM_eq] at hc
    obtain ⟨C1, C2⟩ := lin_ok hξ h1 hC (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2
    obtain ⟨W1, W2⟩ := lin_ok hξ h1 hW (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2
    obtain ⟨X1, X2⟩ := lin_ok hξ h2 hX (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2
    rw [zero_add] at C1 W1 X1
    obtain ⟨ic, hc, I1, I2, I3⟩ := inv_ok hξ (.inl rfl) (by norm_num) C1 C2 hc
    obtain ⟨iw, hc, J1, J2, J3⟩ := isq_ok hξ (.inl ⟨rfl, rfl⟩) (by norm_num) W1 W2 hc
    have Z := (hb.mul hξ I1).sm hξ (e := 3) (by simpa using h3)
    have X' := X1.sm hξ (u := 2 ^ 160) (ρ := 1) (t := 2 ^ 160) (e := 0) (by push_cast; norm_num)
    have N := (Z.cg (s' := 2 ^ 240) (f' := v.g * (b * (1 / dot v.w C))) (by ring)).add (X'.cg (s' := 2 ^ 240) (f' := dot v.x X) (by ring)) (by rw [sm_len, sm_len, mul_len lb I2, X2])
    have lN : (((bm.mul ic).sm d.g 3).add ((lin d.x Xm zM).sm (2 ^ 160) 0)).a.length = 4 := add_len (by rw [sm_len, mul_len lb I2]) (by rw [sm_len, X2])
    obtain ⟨m, hc, M1, M2⟩ := norm_ok hξ (by norm_num) N hc
    have T := (M1.mul hξ J1).cg (s' := 2 ^ 220) (f' := trVal W X C b v) (by rw [trVal]; ring)
    obtain ⟨q, k1, k2, k3, k4⟩ := ih (ha.add T (by rw [la, mul_len (by rw [M2, lN]) J2])) (add_len la (mul_len (by rw [M2, lN]) J2)) hc
    refine ⟨q, k1, k2, by rwa [List.map_cons, List.sum_cons, ← add_assoc], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨⟨I3, J3⟩, k4⟩

/-- **One row of triangle nodes.** -/
theorem tgRow_ok (hξ : ∀ i, |ξ i| ≤ 1) {Wm Xm : List Mo} {W X : List ℝ} (hW : Ms ξ Wm W) (hX : Ms ξ Xm X)
    {nd nv} (hn : List.Forall₂ Nd.ok nd nv) {acc : Mo} {a : ℝ} (ha : Sem ξ (2 ^ 220) acc a) (la : acc.a.length = 4) {c : Mo → Bool} (hc : tgRow Wm Xm nd acc c = true) :
    ∃ q, c q = true ∧ q.a.length = 4 ∧ Sem ξ (2 ^ 220) q (a + (nv.map (tgVal W X)).sum) ∧ ∀ v ∈ nv, 0 < dot v.w W := by
  induction hn generalizing acc a c with
  | nil => exact ⟨acc, hc, la, by simpa using ha, by simp⟩
  | @cons d v nd nv h _ ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [tgRow, fM_eq] at hc
    obtain ⟨W1, W2⟩ := lin_ok hξ h1 hW (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2
    obtain ⟨X1, X2⟩ := lin_ok hξ h2 hX (zM_ok _).1 (zM_ok 1 (ξ := ξ)).2
    rw [zero_add] at W1 X1
    obtain ⟨iw, hc, J1, J2, J3⟩ := isq_ok hξ (.inl ⟨rfl, rfl⟩) (by norm_num) W1 W2 hc
    obtain ⟨m, hc, M1, M2⟩ := norm_ok hξ (by norm_num) X1 hc
    have T := (M1.mul hξ J1).cg (s' := 2 ^ 220) (f' := tgVal W X v) (by rw [tgVal]; ring)
    obtain ⟨q, k1, k2, k3, k4⟩ := ih (ha.add T (by rw [la, mul_len (by rw [M2, X2]) J2])) (add_len la (mul_len (by rw [M2, X2]) J2)) hc
    refine ⟨q, k1, k2, by rwa [List.map_cons, List.sum_cons, ← add_assoc], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨J3, k4⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
