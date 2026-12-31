/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The length map of the four-piece map on one right-angled hexagon, in the Klein disk.
Three trapezoids and a central triangle with parameters in `[0, 1]²`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real unitInterval

def cross (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- The data of the four pieces: three directions in positive order, the height `h` of the cuffs, the height `k` of the
central triangle, and the position `p i r` of the point with parameter `r` on cuff `i`. -/
structure Frame where
  n : Fin 3 → ℝ × ℝ
  h : ℝ
  k : ℝ
  p : Fin 3 → ℝ → ℝ
  k_pos : 0 < k
  k_lt : k < h
  turn : ∀ i, 0 < cross (n i) (n (i + 1))
  p_cont : ∀ i, Continuous (p i)
  p_anti : ∀ i, StrictAnti (p i)
  p_pos : ∀ i r, 0 < p i r
  p_lt : ∀ i r, p i r < 1

namespace Frame
variable (A B : Frame)

def α (i : Fin 3) (r v : ℝ) : ℝ := (1 - v) * A.h * A.p i r + v * A.k * (1 - r)
def β (i : Fin 3) (r v : ℝ) : ℝ := (1 - v) * A.h * (1 - A.p i r) + v * A.k * r

/-- The trapezoid between cuff `i` (`v = 0`) and the side of the triangle (`v = 1`). -/
def trap (i : Fin 3) (r v : ℝ) : ℝ × ℝ := A.α i r v • A.n i + A.β i r v • A.n (i + 1)

/-- The point of the triangle with barycentric coordinates `c`. -/
def bary (c : Fin 3 → ℝ) : ℝ × ℝ := (A.k * c 0) • A.n 0 + (A.k * c 1) • A.n 1 + (A.k * c 2) • A.n 2

def tri (r v : ℝ) : ℝ × ℝ := A.bary ![1 - r, r * (1 - v), r * v]

/-- The four squares. -/
abbrev Squares := (Fin 3 × I × I) ⊕ (I × I)

def map : Squares → ℝ × ℝ
  | .inl (i, r, v) => A.trap i r v
  | .inr (r, v) => A.tri r v

/-- Coordinates of a point of the glued squares that do not depend on the frame. -/
def side (i : Fin 3) (r : ℝ) : Fin 3 → ℝ := fun j => if j = i then 1 - r else if j = i + 1 then r else 0

open Classical in
def code : Squares → (Fin 3 → ℝ) ⊕ (Fin 3 × I × I)
  | .inl (i, r, v) => if v = 1 then .inl (side i r) else .inr (i, r, v)
  | .inr (r, v) => .inl ![1 - (r : ℝ), r * (1 - v), r * v]

/-- Nonnegative coordinates with sum one. -/
def Simplex (c : Fin 3 → ℝ) : Prop := (∀ i, 0 ≤ c i) ∧ c 0 + c 1 + c 2 = 1

theorem rot {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) : f i + f (i + 1) + f (i + 2) = f 0 + f 1 + f 2 := by
  fin_cases i
  · rfl
  · change f 1 + f 2 + f 0 = _; abel
  · change f 2 + f 0 + f 1 = _; abel

theorem side_simplex (i : Fin 3) (r : I) : Simplex (side i r) := by
  have h0 := r.2.1; have h1 := r.2.2
  constructor
  · intro j; unfold side; split_ifs <;> linarith
  · rw [← rot (side i r) i]; fin_cases i <;> simp [side]

theorem tri_simplex (r v : I) : Simplex ![1 - (r : ℝ), r * (1 - v), r * v] := by
  have h0 := r.2.1; have h1 := r.2.2; have k0 := v.2.1; have k1 := v.2.2
  constructor
  · intro j; fin_cases j
    · change 0 ≤ 1 - (r : ℝ); linarith
    · change 0 ≤ (r : ℝ) * (1 - v); exact mul_nonneg h0 (by linarith)
    · change 0 ≤ (r : ℝ) * v; exact mul_nonneg h0 k0
  · change 1 - (r : ℝ) + r * (1 - v) + r * v = 1; ring

theorem bary_rot (c : Fin 3 → ℝ) (i : Fin 3) :
    A.bary c = (A.k * c i) • A.n i + (A.k * c (i + 1)) • A.n (i + 1) + (A.k * c (i + 2)) • A.n (i + 2) :=
  (rot (fun j => (A.k * c j) • A.n j) i).symm

theorem trap_one (i : Fin 3) (r : ℝ) : A.trap i r 1 = A.bary (side i r) := by
  rw [A.bary_rot _ i]
  have e : (side i r) i = 1 - r ∧ side i r (i + 1) = r ∧ side i r (i + 2) = 0 := by fin_cases i <;> simp [side]
  rw [e.1, e.2.1, e.2.2]; simp [trap, α, β]

theorem ab_sum (i : Fin 3) (r v : ℝ) : A.α i r v + A.β i r v = (1 - v) * A.h + v * A.k := by simp only [α, β]; ring

theorem α_pos (i : Fin 3) (r v : I) (hv : v ≠ 1) : 0 < A.α i r v := by
  have h1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun e => hv (Subtype.ext e)
  have := mul_pos (mul_pos (sub_pos.mpr h1) (A.k_pos.trans A.k_lt)) (A.p_pos i r)
  have := mul_nonneg (mul_nonneg v.2.1 A.k_pos.le) (sub_nonneg.mpr r.2.2)
  unfold α; linarith

theorem β_pos (i : Fin 3) (r v : I) (hv : v ≠ 1) : 0 < A.β i r v := by
  have h1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun e => hv (Subtype.ext e)
  have := mul_pos (mul_pos (sub_pos.mpr h1) (A.k_pos.trans A.k_lt)) (sub_pos.mpr (A.p_lt i r))
  have := mul_nonneg (mul_nonneg v.2.1 A.k_pos.le) r.2.1
  unfold β; linarith

section Plane
variable {u v w : ℝ × ℝ}

theorem cone_unique (h : 0 < cross u v) {a b a' b' : ℝ} (e : a • u + b • v = a' • u + b' • v) : a = a' ∧ b = b' := by
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  unfold cross at h
  constructor <;> apply mul_right_cancel₀ h.ne'
  · linear_combination v.2 * e1 - v.1 * e2
  · linear_combination u.1 * e2 - u.2 * e1

theorem cones_disjoint (h : 0 < cross u v) (h' : 0 < cross v w) {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b')
    (e : a • u + b • v = a' • v + b' • w) : False := by
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have : -(a * cross u v) = b' * cross v w := by unfold cross; linear_combination v.1 * e2 - v.2 * e1
  nlinarith [mul_pos ha h, mul_pos hb h']

/-- The height over the side `u v`: it is `cross u v` on the line through `u` and `v`. -/
theorem height (a b c : ℝ) : cross u (a • u + b • v + c • w) + cross (a • u + b • v + c • w) v =
    (a + b) * cross u v - c * (cross v w + cross w u) := by
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem triangle_unique (h : 0 < cross u v) (h' : 0 < cross v w) (h'' : 0 < cross w u) {a b c a' b' c' : ℝ} (hs : a + b + c = a' + b' + c')
    (e : a • u + b • v + c • w = a' • u + b' • v + c' • w) : a = a' ∧ b = b' ∧ c = c' := by
  have q := height (u := u) (v := v) (w := w) a b c
  rw [e, height] at q
  have hc : c = c' := by
    have : (c - c') * (cross u v + cross v w + cross w u) = 0 := by linear_combination q + cross u v * hs
    rcases mul_eq_zero.mp this with t | t <;> linarith
  subst hc
  obtain ⟨x, y⟩ := cone_unique h (add_right_cancel e)
  exact ⟨x, y, rfl⟩

end Plane

theorem turn' (i : Fin 3) : 0 < cross (A.n (i + 1)) (A.n (i + 2)) ∧ 0 < cross (A.n (i + 2)) (A.n i) := by
  fin_cases i
  · exact ⟨A.turn 1, A.turn 2⟩
  · exact ⟨A.turn 2, A.turn 0⟩
  · exact ⟨A.turn 0, A.turn 1⟩

theorem bary_inj {c d : Fin 3 → ℝ} (hc : Simplex c) (hd : Simplex d) (e : A.bary c = A.bary d) : c = d := by
  obtain ⟨x, y, z⟩ := triangle_unique (A.turn 0) (A.turn' 0).1 (A.turn' 0).2 (by linear_combination A.k * (hc.2 - hd.2)) e
  funext j
  fin_cases j
  · exact mul_left_cancel₀ A.k_pos.ne' x
  · exact mul_left_cancel₀ A.k_pos.ne' y
  · exact mul_left_cancel₀ A.k_pos.ne' z

theorem trap_ne_bary (i : Fin 3) (r v : I) (hv : v ≠ 1) {c : Fin 3 → ℝ} (hc : Simplex c) : A.trap i r v ≠ A.bary c := by
  intro e
  have h1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun e => hv (Subtype.ext e)
  rw [A.bary_rot c i] at e
  have q := height (u := A.n i) (v := A.n (i + 1)) (w := A.n (i + 2)) (A.α i r v) (A.β i r v) 0
  rw [zero_smul, add_zero, show A.α i r v • A.n i + A.β i r v • A.n (i + 1) = A.trap i r v from rfl, e, height, A.ab_sum] at q
  have s : c i + c (i + 1) + c (i + 2) = 1 := (rot c i).trans hc.2
  have t := A.turn i; have t' := A.turn' i
  have c2 := hc.1 (i + 2)
  have p1 : 0 < (1 - (v : ℝ)) * (A.h - A.k) * cross (A.n i) (A.n (i + 1)) := mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr A.k_lt)) t
  have p2 : 0 ≤ A.k * c (i + 2) * cross (A.n i) (A.n (i + 1)) := mul_nonneg (mul_nonneg A.k_pos.le c2) t.le
  have p3 : 0 ≤ A.k * c (i + 2) * (cross (A.n (i + 1)) (A.n (i + 2)) + cross (A.n (i + 2)) (A.n i)) :=
    mul_nonneg (mul_nonneg A.k_pos.le c2) (add_pos t'.1 t'.2).le
  have : c i + c (i + 1) = 1 - c (i + 2) := by linarith
  rw [← mul_add, this] at q
  nlinarith

theorem trap_inj {i j : Fin 3} {r v r' v' : I} (hv : v ≠ 1) (hv' : v' ≠ 1) (e : A.trap i r v = A.trap j r' v') : (i, r, v) = (j, r', v') := by
  have ap := A.α_pos i r v hv; have bp := A.β_pos i r v hv; have ap' := A.α_pos j r' v' hv'; have bp' := A.β_pos j r' v' hv'
  have cases : j = i ∨ j = i + 1 ∨ i = j + 1 := by fin_cases i <;> fin_cases j <;> simp
  rcases cases with rfl | rfl | rfl
  · obtain ⟨x, y⟩ := cone_unique (A.turn j) e
    have hvv : (v : ℝ) = v' := by
      have s := A.ab_sum j r v; have s' := A.ab_sum j r' v'
      have : ((v : ℝ) - v') * (A.h - A.k) = 0 := by linear_combination s - s' - x - y
      rcases mul_eq_zero.mp this with t | t
      · linarith
      · linarith [A.k_lt]
    have h1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun e => hv (Subtype.ext e)
    have mono : StrictAnti fun t : ℝ => A.α j t v := by
      intro s t st
      have a := mul_lt_mul_of_pos_left (A.p_anti j st) (mul_pos (sub_pos.mpr h1) (A.k_pos.trans A.k_lt))
      have b := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 - s by linarith) (mul_nonneg v.2.1 A.k_pos.le)
      simp only [α]; linarith
    have hr : (r : ℝ) = r' := mono.injective (by simpa only [hvv] using x)
    rw [Subtype.ext hvv, Subtype.ext hr]
  · exact (cones_disjoint (A.turn i) (A.turn (i + 1)) ap bp' e).elim
  · exact (cones_disjoint (A.turn j) (A.turn (j + 1)) ap' bp e.symm).elim

/-- Two parameters give the same point exactly when their codes agree. The code does not depend on the frame. -/
theorem map_eq_iff (x y : Squares) : A.map x = A.map y ↔ code x = code y := by
  classical
  have key (x : Squares) : (∃ c, Simplex c ∧ code x = .inl c ∧ A.map x = A.bary c) ∨
      ∃ i r v, v ≠ (1 : I) ∧ code x = .inr (i, r, v) ∧ A.map x = A.trap i r v := by
    rcases x with ⟨i, r, v⟩ | ⟨r, v⟩
    · by_cases hv : v = 1
      · subst hv; exact Or.inl ⟨side i r, side_simplex i r, by simp [code], A.trap_one i r⟩
      · exact Or.inr ⟨i, r, v, hv, by simp [code, hv], rfl⟩
    · exact Or.inl ⟨_, tri_simplex r v, rfl, rfl⟩
  rcases key x with ⟨c, sc, cx, mx⟩ | ⟨i, r, v, hv, cx, mx⟩ <;> rcases key y with ⟨d, sd, cy, my⟩ | ⟨j, r', v', hv', cy, my⟩ <;> rw [cx, cy, mx, my]
  · exact ⟨fun e => congrArg _ (A.bary_inj sc sd e), fun e => congrArg _ (Sum.inl.inj e)⟩
  · exact ⟨fun e => (A.trap_ne_bary j r' v' hv' sc e.symm).elim, fun e => by cases e⟩
  · exact ⟨fun e => (A.trap_ne_bary i r v hv sd e).elim, fun e => by cases e⟩
  · exact ⟨fun e => congrArg _ (A.trap_inj hv hv' e), fun e => by cases Sum.inr.inj e; rfl⟩

theorem map_continuous : Continuous A.map := by
  have := A.p_cont
  have e : A.map = Sum.elim (fun x : Fin 3 × I × I => A.trap x.1 x.2.1 x.2.2) (fun x : I × I => A.tri x.1 x.2) := by
    funext x; rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  rw [e]
  apply Continuous.sumElim
  · rw [continuous_prod_of_discrete_left]
    intro i
    simp only [trap, α, β]
    fun_prop
  · simp only [tri, bary]
    change Continuous fun x : I × I => (A.k * (1 - (x.1 : ℝ))) • A.n 0 + (A.k * ((x.1 : ℝ) * (1 - x.2))) • A.n 1 + (A.k * ((x.1 : ℝ) * x.2)) • A.n 2
    fun_prop

/-- The hexagon as the union of the four pieces. -/
def hexagon : Set (ℝ × ℝ) := Set.range A.map

def toHexagon : Squares → A.hexagon := Set.rangeFactorization A.map

theorem quotient : Topology.IsQuotientMap A.toHexagon := by
  have c : Continuous A.toHexagon := A.map_continuous.subtype_mk _
  exact c.isClosedMap.isQuotientMap c Set.rangeFactorization_surjective

def lengthFun (z : A.hexagon) : B.hexagon := B.toHexagon z.2.choose

theorem lengthFun_apply (x : Squares) : A.lengthFun B (A.toHexagon x) = B.toHexagon x := by
  apply Subtype.ext
  change B.map (A.toHexagon x).2.choose = B.map x
  rw [B.map_eq_iff, ← A.map_eq_iff]
  exact (A.toHexagon x).2.choose_spec

theorem lengthFun_continuous : Continuous (A.lengthFun B) := by
  rw [A.quotient.continuous_iff, show A.lengthFun B ∘ A.toHexagon = B.toHexagon from funext (A.lengthFun_apply B)]
  exact B.quotient.continuous

/-- **The length map of one hexagon**: equal parameters at two frames. -/
def lengthMap : A.hexagon ≃ₜ B.hexagon where
  toFun := A.lengthFun B
  invFun := B.lengthFun A
  left_inv z := by obtain ⟨x, rfl⟩ := A.quotient.surjective z; rw [lengthFun_apply, lengthFun_apply]
  right_inv z := by obtain ⟨x, rfl⟩ := B.quotient.surjective z; rw [lengthFun_apply, lengthFun_apply]
  continuous_toFun := A.lengthFun_continuous B
  continuous_invFun := B.lengthFun_continuous A

theorem lengthMap_apply (x : Squares) : (A.lengthMap B (A.toHexagon x) : ℝ × ℝ) = B.map x := congrArg Subtype.val (A.lengthFun_apply B x)

end Frame
/-! ## The frame of a hexagon with cuffs of half-lengths `a i` -/

def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

theorem dot_smul_right (t : ℝ) (x y : ℝ × ℝ) : dot x (t • y) = t * dot x y := by simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem dot_add_right (x y z : ℝ × ℝ) : dot x (y + z) = dot x y + dot x z := by simp only [dot, Prod.fst_add, Prod.snd_add]; ring
theorem dot_comm (x y : ℝ × ℝ) : dot x y = dot y x := by simp only [dot]; ring

theorem cosh_lt : cosh 1.755 < 3 := by
  have e1 : exp 1.755 ^ 4 = exp 1 ^ 7 * exp 0.02 := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num
  have e2 : exp 1 ^ 7 < 2.7182818286 ^ 7 := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  have e3 : exp 0.02 ≤ 1 / 0.98 := by
    have := add_one_le_exp (-0.02 : ℝ)
    rw [exp_neg] at this
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left this (exp_pos 0.02).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at this
    linarith
  have e4 : exp 1.755 < 5.8 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [e1]
    calc exp 1 ^ 7 * exp 0.02 ≤ 2.7182818286 ^ 7 * (1 / 0.98) := mul_le_mul e2.le e3 (exp_pos _).le (by positivity)
      _ < 5.8 ^ 4 := by norm_num
  have e5 : 1 ≤ exp (1.755 : ℝ) := one_le_exp (by norm_num)
  have e6 := mul_inv_cancel₀ (exp_pos (1.755 : ℝ)).ne'
  have e7 : 0 < (exp (1.755 : ℝ))⁻¹ := inv_pos.mpr (exp_pos _)
  rw [cosh_eq, exp_neg]
  nlinarith [mul_nonneg (sub_nonneg.mpr e5) (sub_pos.mpr e4).le]

/-- Half-lengths of the three cuffs. The text uses `1.365 ≤ a i ≤ 1.755`. -/
structure HalfLengths where
  a : Fin 3 → ℝ
  pos : ∀ i, 0 < a i
  le : ∀ i, a i ≤ 1.755

namespace HalfLengths
variable (H : HalfLengths)

/-- The square of the side `i` of the triangle of normals. -/
def x (i : Fin 3) : ℝ := 2 * (cosh (H.a i) + 1)

theorem x_gt (i) : 4 < H.x i := by have := one_lt_cosh.mpr (H.pos i).ne'; unfold x; linarith
theorem x_lt (i) : H.x i < 8 := by
  have : cosh (H.a i) ≤ cosh 1.755 := cosh_le_cosh.mpr (by rw [abs_of_pos (H.pos i), abs_of_pos (by norm_num)]; exact H.le i)
  have := cosh_lt; unfold x; linarith

def Δ : ℝ := 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2
/-- The square of the circumradius. -/
def T : ℝ := H.x 0 * H.x 1 * H.x 2 / H.Δ
def g (i : Fin 3) : ℝ := H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i) / (2 * √H.Δ)
def τ : ℝ := √(H.T - 1)

theorem Δ_pos : 0 < H.Δ := by
  have a := H.x_gt 0; have b := H.x_gt 1; have c := H.x_gt 2; have a' := H.x_lt 0; have b' := H.x_lt 1; have c' := H.x_lt 2
  have u : 0 < H.x 1 + H.x 2 - H.x 0 := by linarith
  have v : 0 < H.x 2 + H.x 0 - H.x 1 := by linarith
  have w : 0 < H.x 0 + H.x 1 - H.x 2 := by linarith
  have := mul_pos u v; have := mul_pos v w; have := mul_pos w u
  unfold Δ; nlinarith

theorem T_mul : H.T * H.Δ = H.x 0 * H.x 1 * H.x 2 := div_mul_cancel₀ _ H.Δ_pos.ne'

theorem T_gt : 1 < H.T := by
  have a := H.x_gt 0
  rw [T, lt_div_iff₀ H.Δ_pos, one_mul]
  have e : H.x 0 * H.x 1 * H.x 2 - H.x 0 / 4 * H.Δ = H.x 0 / 4 * (H.x 0 - H.x 1 - H.x 2) ^ 2 := by unfold Δ; ring
  have : 0 ≤ H.x 0 / 4 * (H.x 0 - H.x 1 - H.x 2) ^ 2 := by positivity
  nlinarith [H.Δ_pos]

theorem T_pos : 0 < H.T := one_pos.trans H.T_gt
theorem τ_pos : 0 < H.τ := sqrt_pos.mpr (sub_pos.mpr H.T_gt)
theorem τ_sq : H.τ ^ 2 = H.T - 1 := sq_sqrt (sub_pos.mpr H.T_gt).le

theorem g_pos (i) : 0 < H.g i := by
  have := H.x_gt i; have := H.x_gt (i + 1); have := H.x_gt (i + 2); have := H.x_lt i
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos two_pos (sqrt_pos.mpr H.Δ_pos))

theorem g_mul (i) : 2 * √H.Δ * H.g i = H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i) :=
  mul_div_cancel₀ _ (mul_pos two_pos (sqrt_pos.mpr H.Δ_pos)).ne'

theorem g_g (i j) : 4 * H.Δ * (H.g i * H.g j) = H.x i * (H.x (i + 1) + H.x (i + 2) - H.x i) * (H.x j * (H.x (j + 1) + H.x (j + 2) - H.x j)) := by
  rw [← g_mul, ← g_mul]; linear_combination -4 * H.g i * H.g j * sq_sqrt H.Δ_pos.le

/-- The vertices of the triangle of normals. The first one is on the positive axis. -/
def n : Fin 3 → ℝ × ℝ :=
  ![(√H.T, 0), ((H.T - H.x 0 / 2) / √H.T, H.g 0 / √H.T), ((H.T - H.x 2 / 2) / √H.T, -H.g 2 / √H.T)]

theorem dot_self (i) : dot (H.n i) (H.n i) = H.T := by
  have r := sqrt_pos.mpr H.T_pos; have r2 := sq_sqrt H.T_pos.le; have d := H.Δ_pos; have t := H.T_mul
  have g0 : 4 * H.Δ * (H.g 0 * H.g 0) = H.x 0 * (H.x 1 + H.x 2 - H.x 0) * (H.x 0 * (H.x 1 + H.x 2 - H.x 0)) := H.g_g 0 0
  have g2 : 4 * H.Δ * (H.g 2 * H.g 2) = H.x 2 * (H.x 0 + H.x 1 - H.x 2) * (H.x 2 * (H.x 0 + H.x 1 - H.x 2)) := H.g_g 2 2
  fin_cases i
  · change √H.T * √H.T + 0 * 0 = H.T; linear_combination r2
  · change (H.T - H.x 0 / 2) / √H.T * ((H.T - H.x 0 / 2) / √H.T) + H.g 0 / √H.T * (H.g 0 / √H.T) = H.T
    have e : (H.T - H.x 0 / 2) ^ 2 + H.g 0 * H.g 0 = H.T ^ 2 := by
      apply mul_left_cancel₀ (mul_pos four_pos d).ne'
      simp only [Δ] at *; linear_combination g0 - 4 * H.x 0 * t
    field_simp; rw [r2]; linear_combination 4 * e
  · change (H.T - H.x 2 / 2) / √H.T * ((H.T - H.x 2 / 2) / √H.T) + -H.g 2 / √H.T * (-H.g 2 / √H.T) = H.T
    have e : (H.T - H.x 2 / 2) ^ 2 + H.g 2 * H.g 2 = H.T ^ 2 := by
      apply mul_left_cancel₀ (mul_pos four_pos d).ne'
      simp only [Δ] at *; linear_combination g2 - 4 * H.x 2 * t
    field_simp; rw [r2]; linear_combination 4 * e

theorem dot_next (i) : dot (H.n i) (H.n (i + 1)) = H.T - H.x i / 2 := by
  have r := sqrt_pos.mpr H.T_pos; have r2 := sq_sqrt H.T_pos.le; have d := H.Δ_pos; have t := H.T_mul
  have g02 : 4 * H.Δ * (H.g 0 * H.g 2) = H.x 0 * (H.x 1 + H.x 2 - H.x 0) * (H.x 2 * (H.x 0 + H.x 1 - H.x 2)) := H.g_g 0 2
  fin_cases i
  · change √H.T * ((H.T - H.x 0 / 2) / √H.T) + 0 * (H.g 0 / √H.T) = H.T - H.x 0 / 2; field_simp; ring
  · change (H.T - H.x 0 / 2) / √H.T * ((H.T - H.x 2 / 2) / √H.T) + H.g 0 / √H.T * (-H.g 2 / √H.T) = H.T - H.x 1 / 2
    have e : (H.T - H.x 0 / 2) * (H.T - H.x 2 / 2) - H.g 0 * H.g 2 = H.T * (H.T - H.x 1 / 2) := by
      apply mul_left_cancel₀ (mul_pos four_pos d).ne'
      simp only [Δ] at *; linear_combination -g02 + 2 * (H.x 1 - H.x 0 - H.x 2) * t
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (mul_pos r r).ne']; linear_combination e - (H.T - H.x 1 / 2) * r2
  · change (H.T - H.x 2 / 2) / √H.T * √H.T + -H.g 2 / √H.T * 0 = H.T - H.x 2 / 2; field_simp; ring

theorem cross_next (i) : cross (H.n i) (H.n (i + 1)) = H.g i := by
  have r := sqrt_pos.mpr H.T_pos; have r2 := sq_sqrt H.T_pos.le; have s := sqrt_pos.mpr H.Δ_pos; have t := H.T_mul
  have g0 : 2 * √H.Δ * H.g 0 = H.x 0 * (H.x 1 + H.x 2 - H.x 0) := H.g_mul 0
  have g1 : 2 * √H.Δ * H.g 1 = H.x 1 * (H.x 2 + H.x 0 - H.x 1) := H.g_mul 1
  have g2 : 2 * √H.Δ * H.g 2 = H.x 2 * (H.x 0 + H.x 1 - H.x 2) := H.g_mul 2
  fin_cases i
  · change √H.T * (H.g 0 / √H.T) - 0 * ((H.T - H.x 0 / 2) / √H.T) = H.g 0; field_simp; ring
  · change (H.T - H.x 0 / 2) / √H.T * (-H.g 2 / √H.T) - H.g 0 / √H.T * ((H.T - H.x 2 / 2) / √H.T) = H.g 1
    have e : (H.T - H.x 0 / 2) * -H.g 2 - H.g 0 * (H.T - H.x 2 / 2) = H.T * H.g 1 := by
      apply mul_left_cancel₀ (mul_pos two_pos s).ne'
      simp only [Δ] at t
      linear_combination -(H.T - H.x 0 / 2) * g2 - (H.T - H.x 2 / 2) * g0 - H.T * g1 - t
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_iff (mul_pos r r).ne']; linear_combination e - H.g 1 * r2
  · change (H.T - H.x 2 / 2) / √H.T * 0 - -H.g 2 / √H.T * √H.T = H.g 2; field_simp; ring

/-- The position of the point with arclength fraction `r` on cuff `i`. -/
def p (i : Fin 3) (r : ℝ) : ℝ := cosh (H.a i * (1 - r)) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r))

theorem den_pos (i r) : 0 < cosh (H.a i * (1 - r)) + cosh (H.a i * r) := add_pos (cosh_pos _) (cosh_pos _)

theorem p_hasDerivAt (i r) :
    HasDerivAt (H.p i) (-(H.a i * sinh (H.a i)) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2) r := by
  have u : HasDerivAt (fun r => cosh (H.a i * (1 - r))) (sinh (H.a i * (1 - r)) * (H.a i * -1)) r :=
    (((hasDerivAt_id r).const_sub 1).const_mul (H.a i)).cosh
  have w : HasDerivAt (fun r => cosh (H.a i * r)) (sinh (H.a i * r) * (H.a i * 1)) r := ((hasDerivAt_id r).const_mul (H.a i)).cosh
  refine (u.div (u.add w) (H.den_pos i r).ne').congr_deriv ?_
  have s : sinh (H.a i) = sinh (H.a i * (1 - r)) * cosh (H.a i * r) + cosh (H.a i * (1 - r)) * sinh (H.a i * r) := by
    rw [← sinh_add]; congr 1; ring
  rw [s]; simp only [Pi.add_apply]; congr 1; ring

theorem p_deriv_neg (i r) : -(H.a i * sinh (H.a i)) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2 < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (H.pos i) (sinh_pos_iff.mpr (H.pos i)))) (pow_pos (H.den_pos i r) 2)

/-- The frame of the hexagon. -/
def frame : Frame where
  n := H.n
  h := 1 / H.τ
  k := H.τ / H.T
  p := H.p
  k_pos := div_pos H.τ_pos H.T_pos
  k_lt := by rw [div_lt_div_iff₀ H.T_pos H.τ_pos]; nlinarith [H.τ_sq]
  turn i := by rw [H.cross_next]; exact H.g_pos i
  p_cont i := continuous_iff_continuousAt.mpr fun r => (H.p_hasDerivAt i r).continuousAt
  p_anti i := strictAnti_of_deriv_neg fun r => by rw [(H.p_hasDerivAt i r).deriv]; exact H.p_deriv_neg i r
  p_pos i r := div_pos (cosh_pos _) (H.den_pos i r)
  p_lt i r := by unfold p; rw [div_lt_one (H.den_pos i r)]; linarith [cosh_pos (H.a i * r)]

/-! ### Cuffs and seams -/

/-- The Lorentz form with time coordinate first. -/
def mink (X Y : ℝ × (ℝ × ℝ)) : ℝ := dot X.2 Y.2 - X.1 * Y.1

/-- The unit normals of the seams. -/
def N (i : Fin 3) : ℝ × (ℝ × ℝ) := (H.τ, H.n i)

theorem mink_N (i) : mink (H.N i) (H.N i) = 1 ∧ mink (H.N i) (H.N (i + 1)) = -cosh (H.a i) := by
  have s := H.τ_sq
  constructor
  · simp only [mink, N, H.dot_self]; linear_combination -s
  · simp only [mink, N, H.dot_next, x]; linear_combination -s

/-- The point of the hyperboloid with arclength fraction `r` on cuff `i`. -/
def cuff (i : Fin 3) (r : ℝ) : ℝ × (ℝ × ℝ) :=
  (1 / sinh (H.a i)) • (cosh (H.a i * (1 - r)) • H.N i + cosh (H.a i * r) • H.N (i + 1))

theorem mink_comb (X Y : ℝ × (ℝ × ℝ)) (q s t s' t' : ℝ) : mink (q • (s • X + t • Y)) (q • (s' • X + t' • Y)) =
    q ^ 2 * (s * s' * mink X X + (s * t' + t * s') * mink X Y + t * t' * mink Y Y) := by
  simp only [mink, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The points of a cuff are on the hyperboloid and `r` is the fraction of arclength. -/
theorem mink_cuff (i r r') : mink (H.cuff i r) (H.cuff i r') = -cosh (H.a i * (r - r')) := by
  have s := (sinh_pos_iff.mpr (H.pos i)).ne'
  rw [cuff, cuff, mink_comb, (H.mink_N i).1, (H.mink_N i).2, (H.mink_N (i + 1)).1]
  have c (t : ℝ) : cosh (H.a i * (1 - t)) = cosh (H.a i) * cosh (H.a i * t) - sinh (H.a i) * sinh (H.a i * t) := by rw [← cosh_sub]; congr 1; ring
  have e : cosh (H.a i * (r - r')) = cosh (H.a i * r) * cosh (H.a i * r') - sinh (H.a i * r) * sinh (H.a i * r') := by rw [← cosh_sub]; congr 1; ring
  rw [c, c, e, one_div, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 s)]
  linear_combination -cosh (H.a i * r) * cosh (H.a i * r') * cosh_sq' (H.a i)

/-- The Klein projection of a cuff is the outer side of the trapezoid. -/
theorem cuff_proj (i r) : 0 < (H.cuff i r).1 ∧ (H.cuff i r).2 = (H.cuff i r).1 • H.frame.trap i r 0 := by
  have s := sinh_pos_iff.mpr (H.pos i); have q := H.τ_pos; have d := H.den_pos i r
  have e : (H.cuff i r).1 = 1 / sinh (H.a i) * ((cosh (H.a i * (1 - r)) + cosh (H.a i * r)) * H.τ) := by
    simp only [cuff, N, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e]
  simp only [cuff, N, Prod.smul_snd, Prod.snd_add, Frame.trap, Frame.α, Frame.β, frame, p, smul_add, smul_smul]
  congr 2 <;> field_simp <;> ring

/-- The edges `r = 0` and `r = 1` of trapezoid `i` are on the seams `i` and `i + 1`. -/
theorem seam (i v) : dot (H.n i) (H.frame.trap i 0 v) = H.τ ∧ dot (H.n (i + 1)) (H.frame.trap i 1 v) = H.τ := by
  have q := H.τ_pos; have t := H.T_pos; have s := H.τ_sq; have c := cosh_pos (H.a i)
  have c' : 1 + cosh (H.a i) ≠ 0 := by positivity
  have c'' : cosh (H.a i) + 1 ≠ 0 := by positivity
  have s' : H.T = H.τ ^ 2 + 1 := by linarith
  have t' : H.τ ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · rw [Frame.trap, dot_add_right, dot_smul_right, dot_smul_right]
    change _ * dot (H.n i) (H.n i) + _ * dot (H.n i) (H.n (i + 1)) = _
    rw [H.dot_self, H.dot_next]
    simp only [Frame.α, Frame.β, frame, p, x, sub_zero, mul_one, mul_zero, cosh_zero, s']
    field_simp; ring
  · rw [Frame.trap, dot_add_right, dot_smul_right, dot_smul_right]
    change _ * dot (H.n (i + 1)) (H.n i) + _ * dot (H.n (i + 1)) (H.n (i + 1)) = _
    rw [H.dot_self, dot_comm, H.dot_next]
    simp only [Frame.α, Frame.β, frame, p, x, sub_self, mul_one, mul_zero, cosh_zero, s']
    field_simp; ring

/-! ### The disk -/

theorem disk_convex {u v : ℝ × ℝ} (hu : dot u u < 1) (hv : dot v v < 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dot ((1 - t) • u + t • v) ((1 - t) • u + t • v) < 1 := by
  have e : dot ((1 - t) • u + t • v) ((1 - t) • u + t • v) = (1 - t) * dot u u + t * dot v v - t * (1 - t) * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (add_nonneg (sq_nonneg (u.1 - v.1)) (sq_nonneg (u.2 - v.2)))
  rw [e]
  rcases h0.eq_or_lt with rfl | h
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left hv h, mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr h1)]

theorem mid_disk (i) : dot (H.frame.k • H.n i) (H.frame.k • H.n i) < 1 := by
  rw [dot_smul_right, dot_comm, dot_smul_right, H.dot_self]
  have e : H.frame.k * (H.frame.k * H.T) = H.τ ^ 2 / H.T := by have := H.T_pos.ne'; change H.τ / H.T * (H.τ / H.T * H.T) = _; field_simp
  rw [e, div_lt_one H.T_pos, H.τ_sq]; linarith

theorem cuff_disk (i r) : dot (H.frame.trap i r 0) (H.frame.trap i r 0) < 1 := by
  obtain ⟨c, e⟩ := H.cuff_proj i r
  have m := H.mink_cuff i r r
  rw [sub_self, mul_zero, cosh_zero, mink, e, dot_smul_right, dot_comm, dot_smul_right] at m
  have : (H.cuff i r).1 * (H.cuff i r).1 * dot (H.frame.trap i r 0) (H.frame.trap i r 0) < (H.cuff i r).1 * (H.cuff i r).1 * 1 := by linarith
  exact lt_of_mul_lt_mul_left this (mul_pos c c).le

/-- The hexagon is in the open unit disk. -/
theorem hexagon_disk {z : ℝ × ℝ} (hz : z ∈ H.frame.hexagon) : dot z z < 1 := by
  obtain ⟨⟨i, r, v⟩ | ⟨r, v⟩, rfl⟩ := hz
  · have e : H.frame.trap i r v = (1 - (v : ℝ)) • H.frame.trap i r 0 + (v : ℝ) • ((1 - (r : ℝ)) • (H.frame.k • H.n i) + (r : ℝ) • (H.frame.k • H.n (i + 1))) := by
      simp only [Frame.trap, Frame.α, Frame.β]; change _ • H.n i + _ • H.n (i + 1) = _ • (_ • H.n i + _ • H.n (i + 1)) + _; module
    change dot (H.frame.trap i r v) (H.frame.trap i r v) < 1
    rw [e]; exact disk_convex (H.cuff_disk i r) (disk_convex (H.mid_disk i) (H.mid_disk (i + 1)) r.2.1 r.2.2) v.2.1 v.2.2
  · have e : H.frame.tri r v = (1 - (r : ℝ)) • (H.frame.k • H.n 0) + (r : ℝ) • ((1 - (v : ℝ)) • (H.frame.k • H.n 1) + (v : ℝ) • (H.frame.k • H.n 2)) := by
      change (H.frame.k * (1 - (r : ℝ))) • H.n 0 + (H.frame.k * ((r : ℝ) * (1 - v))) • H.n 1 + (H.frame.k * ((r : ℝ) * v)) • H.n 2 = _; module
    change dot (H.frame.tri r v) (H.frame.tri r v) < 1
    rw [e]; exact disk_convex (H.mid_disk 0) (disk_convex (H.mid_disk 1) (H.mid_disk 2) v.2.1 v.2.2) r.2.1 r.2.2

/-! ### Derivatives of the charts -/

theorem cross_comb (u v : ℝ × ℝ) (a b c d : ℝ) : cross (a • u + b • v) (c • u + d • v) = (a * d - b * c) * cross u v := by
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The partial derivatives of the chart of a trapezoid and their positive determinant. -/
theorem trap_deriv (i : Fin 3) {r v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : ∃ Zr Zv : ℝ × ℝ,
    HasDerivAt (fun s => H.frame.trap i s v) Zr r ∧ HasDerivAt (fun s => H.frame.trap i r s) Zv v ∧ 0 < cross Zr Zv := by
  set F := H.frame with hF
  set q := -(H.a i * sinh (H.a i)) / (cosh (H.a i * (1 - r)) + cosh (H.a i * r)) ^ 2 with hq
  have q0 : q < 0 := H.p_deriv_neg i r
  have dp : HasDerivAt (F.p i) q r := H.p_hasDerivAt i r
  have a1 : HasDerivAt (fun s => F.α i s v) ((1 - v) * F.h * q + v * F.k * -1) r :=
    (dp.const_mul _).add (((hasDerivAt_id r).const_sub 1).const_mul _)
  have b1 : HasDerivAt (fun s => F.β i s v) ((1 - v) * F.h * -q + v * F.k * 1) r :=
    ((dp.const_sub 1).const_mul _).add ((hasDerivAt_id r).const_mul _)
  have a2 : HasDerivAt (fun s => F.α i r s) (-1 * F.h * F.p i r + 1 * F.k * (1 - r)) v :=
    ((((hasDerivAt_id v).const_sub 1).mul_const _).mul_const _).add (((hasDerivAt_id v).mul_const _).mul_const _)
  have b2 : HasDerivAt (fun s => F.β i r s) (-1 * F.h * (1 - F.p i r) + 1 * F.k * r) v :=
    ((((hasDerivAt_id v).const_sub 1).mul_const _).mul_const _).add (((hasDerivAt_id v).mul_const _).mul_const _)
  refine ⟨_, _, (a1.smul_const (F.n i)).add (b1.smul_const (F.n (i + 1))), (a2.smul_const (F.n i)).add (b2.smul_const (F.n (i + 1))), ?_⟩
  rw [cross_comb]
  refine mul_pos ?_ (F.turn i)
  have e : ((1 - v) * F.h * q + v * F.k * -1) * (-1 * F.h * (1 - F.p i r) + 1 * F.k * r) - ((1 - v) * F.h * -q + v * F.k * 1) * (-1 * F.h * F.p i r + 1 * F.k * (1 - r))
      = ((1 - v) * (F.h * -q) + v * F.k) * (F.h - F.k) := by ring
  rw [e]
  refine mul_pos ?_ (sub_pos.mpr F.k_lt)
  have A : 0 < F.h * -q := mul_pos (F.k_pos.trans F.k_lt) (neg_pos.mpr q0)
  rcases h1.eq_or_lt with rfl | h
  · have := F.k_pos; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) A) (mul_nonneg h0 F.k_pos.le)

/-- The same for the triangle in the frame `∂_r, r⁻¹ ∂_v`. -/
theorem tri_deriv (r v : ℝ) : ∃ Zr Zv : ℝ × ℝ,
    HasDerivAt (fun s => H.frame.tri s v) Zr r ∧ HasDerivAt (fun s => H.frame.tri r s) (r • Zv) v ∧ 0 < cross Zr Zv := by
  set F := H.frame with hF
  have a (s t : ℝ) : F.tri s t = (F.k * (1 - s)) • F.n 0 + (F.k * (s * (1 - t))) • F.n 1 + (F.k * (s * t)) • F.n 2 := rfl
  refine ⟨(F.k * -1) • F.n 0 + (F.k * (1 * (1 - v))) • F.n 1 + (F.k * (1 * v)) • F.n 2, (-F.k) • F.n 1 + F.k • F.n 2, ?_, ?_, ?_⟩
  · simp only [a]
    exact (((((hasDerivAt_id r).const_sub 1).const_mul F.k).smul_const (F.n 0)).add ((((hasDerivAt_id r).mul_const (1 - v)).const_mul F.k).smul_const (F.n 1))).add
      ((((hasDerivAt_id r).mul_const v).const_mul F.k).smul_const (F.n 2))
  · simp only [a]
    refine ((((((hasDerivAt_id v).const_sub 1).const_mul r).const_mul F.k).smul_const (F.n 1)).const_add ((F.k * (1 - r)) • F.n 0) |>.add
      ((((hasDerivAt_id v).const_mul r).const_mul F.k).smul_const (F.n 2))).congr_deriv ?_
    module
  · have e : cross ((F.k * -1) • F.n 0 + (F.k * (1 * (1 - v))) • F.n 1 + (F.k * (1 * v)) • F.n 2) ((-F.k) • F.n 1 + F.k • F.n 2)
        = F.k ^ 2 * (cross (F.n 0) (F.n 1) + cross (F.n 1) (F.n 2) + cross (F.n 2) (F.n 0)) := by
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; exact mul_pos (pow_pos F.k_pos 2) (add_pos (add_pos (F.turn 0) (F.turn 1)) (F.turn 2))

/-! ## The four pieces fill the hexagon -/

/-- The hexagon as a region: behind the three seams and on the inner side of the three cuffs. -/
def region : Set (ℝ × ℝ) := {z | ∀ i, dot (H.n i) z ≤ H.τ ∧ cross (H.n i) z + cross z (H.n (i + 1)) ≤ 1 / H.τ * H.g i}

theorem three (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> simp

theorem add_three (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i ∧ i + 1 + 2 = i := by fin_cases i <;> simp

theorem dot_comb (i : Fin 3) (a b c : ℝ) : dot (H.n i) (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) =
    (a + b + c) * H.T - b * (H.x i / 2) - c * (H.x (i + 2) / 2) := by
  have e := H.dot_next (i + 2)
  rw [(add_three i).2.1, dot_comm] at e
  rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right, H.dot_self, H.dot_next, e]; ring

theorem height_comb (i : Fin 3) (a b c : ℝ) : cross (H.n i) (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) +
    cross (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) (H.n (i + 1)) = (a + b) * H.g i - c * (H.g (i + 1) + H.g (i + 2)) := by
  have e := H.cross_next (i + 1); have f := H.cross_next (i + 2)
  rw [(add_three i).1] at e; rw [(add_three i).2.1] at f
  rw [Frame.height, H.cross_next, e, f]

/-- A point with nonnegative coordinates `a, b, c` is in the region if it satisfies the bounds at its own seams and `a + b + c ≤ 1 / τ`. -/
theorem region_of {i : Fin 3} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 1 / H.τ)
    (d : ∀ j, dot (H.n j) (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) ≤ H.τ) : a • H.n i + b • H.n (i + 1) + c • H.n (i + 2) ∈ H.region := by
  intro j
  refine ⟨d j, ?_⟩
  have g := H.g_pos
  have key (i : Fin 3) {a b c : ℝ} (hc : 0 ≤ c) (hs : a + b + c ≤ 1 / H.τ) :
      cross (H.n i) (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) + cross (a • H.n i + b • H.n (i + 1) + c • H.n (i + 2)) (H.n (i + 1)) ≤ 1 / H.τ * H.g i := by
    rw [height_comb]
    have := mul_nonneg hc (add_pos (g (i + 1)) (g (i + 2))).le
    have := mul_le_mul_of_nonneg_right (show a + b ≤ 1 / H.τ by linarith) (g i).le
    linarith
  rcases three i j with rfl | rfl | rfl
  · exact key _ hc hs
  · have := key (i + 1) (a := b) (b := c) (c := a) ha (by linarith)
    rw [(add_three i).2.2] at this
    rw [(add_three i).1] at this ⊢
    rwa [show a • H.n i + b • H.n (i + 1) + c • H.n (i + 2) = b • H.n (i + 1) + c • H.n (i + 2) + a • H.n i by abel]
  · have := key (i + 2) (a := c) (b := a) (c := b) hb (by linarith)
    rw [show i + 2 + 2 = i + 1 by fin_cases i <;> rfl, (add_three i).2.1] at this
    rw [(add_three i).2.1]
    rwa [show a • H.n i + b • H.n (i + 1) + c • H.n (i + 2) = c • H.n (i + 2) + a • H.n i + b • H.n (i + 1) by abel]

theorem kT : H.frame.k * H.T = H.τ := div_mul_cancel₀ _ H.T_pos.ne'

theorem bary_region {c : Fin 3 → ℝ} (hc : Frame.Simplex c) : H.frame.bary c ∈ H.region := by
  have k := H.frame.k_pos
  have e : H.frame.bary c = (H.frame.k * c 0) • H.n 0 + (H.frame.k * c 1) • H.n (0 + 1) + (H.frame.k * c 2) • H.n (0 + 2) := rfl
  have s : H.frame.k * c 0 + H.frame.k * c 1 + H.frame.k * c 2 = H.frame.k := by linear_combination H.frame.k * hc.2
  have h : H.frame.k < 1 / H.τ := H.frame.k_lt
  rw [e]
  refine H.region_of (mul_nonneg k.le (hc.1 0)) (mul_nonneg k.le (hc.1 1)) (mul_nonneg k.le (hc.1 2)) (by rw [s]; exact h.le) fun j => ?_
  rw [← e, H.frame.bary_rot c j]
  change dot (H.n j) ((H.frame.k * c j) • H.n j + (H.frame.k * c (j + 1)) • H.n (j + 1) + (H.frame.k * c (j + 2)) • H.n (j + 2)) ≤ _
  rw [H.dot_comb]
  have s' : H.frame.k * c j + H.frame.k * c (j + 1) + H.frame.k * c (j + 2) = H.frame.k := by linear_combination H.frame.k * ((Frame.rot c j).trans hc.2)
  have := mul_nonneg (mul_nonneg k.le (hc.1 (j + 1))) (by linarith [H.x_gt j] : 0 ≤ H.x j / 2)
  have := mul_nonneg (mul_nonneg k.le (hc.1 (j + 2))) (by linarith [H.x_gt (j + 2)] : 0 ≤ H.x (j + 2) / 2)
  rw [s', H.kT]; linarith

/-- The seam condition in the cone `i`: it bounds the first or the second coordinate at a fixed sum. -/
theorem dot_cone (i : Fin 3) (a b : ℝ) : dot (H.n i) (a • H.n i + b • H.n (i + 1)) = (a + b) * (H.T - H.x i / 2) + a * (H.x i / 2) ∧
    dot (H.n (i + 1)) (a • H.n i + b • H.n (i + 1)) = (a + b) * (H.T - H.x i / 2) + b * (H.x i / 2) := by
  constructor
  · rw [dot_add_right, dot_smul_right, dot_smul_right, H.dot_self, H.dot_next]; ring
  · rw [dot_add_right, dot_smul_right, dot_smul_right, H.dot_self, dot_comm, H.dot_next]; ring

theorem α_anti (i : Fin 3) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) {r s : ℝ} (rs : r ≤ s) : H.frame.α i s v ≤ H.frame.α i r v := by
  have a := mul_le_mul_of_nonneg_left ((H.frame.p_anti i).antitone rs) (mul_nonneg (sub_nonneg.mpr h1) (H.frame.k_pos.trans H.frame.k_lt).le)
  have b := mul_le_mul_of_nonneg_left (show 1 - s ≤ 1 - r by linarith) (mul_nonneg h0 H.frame.k_pos.le)
  simp only [Frame.α]; linarith

theorem trap_region (i : Fin 3) (r v : I) : H.frame.trap i r v ∈ H.region := by
  by_cases hv : v = 1
  · subst hv; exact (H.frame.trap_one i r).symm ▸ H.bary_region (Frame.side_simplex i r)
  have a := H.frame.α_pos i r v hv; have b := H.frame.β_pos i r v hv; have s := H.frame.ab_sum i r v
  have s0 := H.frame.ab_sum i 0 v; have s1 := H.frame.ab_sum i 1 v
  have x4 := H.x_gt i
  have kh : H.frame.k < H.frame.h := H.frame.k_lt
  have hs : H.frame.α i r v + H.frame.β i r v ≤ 1 / H.τ := by
    change _ ≤ H.frame.h; rw [s]; nlinarith [v.2.1]
  have e : H.frame.trap i r v = H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1) + (0 : ℝ) • H.n (i + 2) := by rw [zero_smul, add_zero]; rfl
  have S := H.seam i v
  change dot _ (H.frame.α i 0 v • H.n i + H.frame.β i 0 v • H.n (i + 1)) = _ ∧ dot _ (H.frame.α i 1 v • H.n i + H.frame.β i 1 v • H.n (i + 1)) = _ at S
  rw [(H.dot_cone i _ _).1, (H.dot_cone i _ _).2, s0, s1] at S
  rw [e]
  refine H.region_of a.le b.le le_rfl (by linarith) fun j => ?_
  rw [zero_smul, add_zero]
  rcases three i j with rfl | rfl | rfl
  · rw [(H.dot_cone _ _ _).1, s]
    have := mul_le_mul_of_nonneg_right (H.α_anti j v.2.1 v.2.2 r.2.1) (by linarith : 0 ≤ H.x j / 2)
    linarith [S.1]
  · rw [(H.dot_cone _ _ _).2, s]
    have q := H.α_anti i v.2.1 v.2.2 r.2.2
    have := mul_le_mul_of_nonneg_right (show H.frame.β i r v ≤ H.frame.β i 1 v by linarith) (by linarith : 0 ≤ H.x i / 2)
    linarith [S.2]
  · have q := H.dot_comb (i + 2) 0 (H.frame.α i r v) (H.frame.β i r v)
    rw [(add_three i).2.1, show i + 2 + 2 = i + 1 by fin_cases i <;> rfl, zero_smul, zero_add, zero_add] at q
    rw [q]
    have y := H.x_gt (i + 2); have z := H.x_gt (i + 1); have t := H.τ_pos; have t2 := H.τ_sq
    have u : (H.frame.α i r v + H.frame.β i r v) * H.τ ^ 2 ≤ H.τ := by
      calc _ ≤ 1 / H.τ * H.τ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = H.τ := by field_simp
    have : H.T = H.τ ^ 2 + 1 := by linarith
    rw [this]
    nlinarith [mul_pos a (by linarith : 0 < H.x (i + 2) / 2 - 1), mul_pos b (by linarith : 0 < H.x (i + 1) / 2 - 1)]

/-- Each point of the closed middle triangle is a value of the fourth square. -/
theorem bary_mem {c : Fin 3 → ℝ} (hc : Frame.Simplex c) : H.frame.bary c ∈ H.frame.hexagon := by
  have h0 := hc.1 0; have h1 := hc.1 1; have h2 := hc.1 2; have s := hc.2
  have key : ∃ v : I, (1 - c 0) * (1 - (v : ℝ)) = c 1 ∧ (1 - c 0) * (v : ℝ) = c 2 := by
    rcases (by linarith : 0 ≤ 1 - c 0).eq_or_lt with q | q
    · exact ⟨0, by rw [← q]; linarith, by rw [← q]; linarith⟩
    · refine ⟨⟨c 2 / (1 - c 0), div_nonneg h2 q.le, by rw [div_le_one q]; linarith⟩, ?_, ?_⟩ <;> dsimp only <;> field_simp <;> linarith
  obtain ⟨v, e1, e2⟩ := key
  refine ⟨.inr (⟨1 - c 0, by linarith, by linarith⟩, v), ?_⟩
  change H.frame.bary ![1 - (1 - c 0), (1 - c 0) * (1 - (v : ℝ)), (1 - c 0) * (v : ℝ)] = _
  rw [e1, e2]; congr 1; funext j; fin_cases j
  · change 1 - (1 - c 0) = c 0; ring
  · rfl
  · rfl

/-- The three closed cones between the normals cover the plane. -/
theorem cone_cover (z : ℝ × ℝ) : ∃ i, 0 ≤ cross (H.n i) z ∧ 0 ≤ cross z (H.n (i + 1)) := by
  by_contra hn
  push Not at hn
  have neg (i) : cross z (H.n i) = -cross (H.n i) z := by unfold cross; ring
  have step (i) (h : 0 ≤ cross (H.n i) z) : 0 < cross (H.n (i + 1)) z := by have := hn i h; rw [neg] at this; linarith
  have rel : H.g 1 * cross (H.n 0) z + H.g 2 * cross (H.n 1) z + H.g 0 * cross (H.n 2) z = 0 := by
    rw [← H.cross_next 0, ← H.cross_next 1, ← H.cross_next 2]
    change cross (H.n 1) (H.n 2) * _ + cross (H.n 2) (H.n 0) * _ + cross (H.n 0) (H.n 1) * _ = 0
    unfold cross; ring
  have g0 := H.g_pos 0; have g1 := H.g_pos 1; have g2 := H.g_pos 2
  have s0 : 0 ≤ cross (H.n 0) z → 0 < cross (H.n 1) z := step 0
  have s1 : 0 ≤ cross (H.n 1) z → 0 < cross (H.n 2) z := step 1
  have s2 : 0 ≤ cross (H.n 2) z → 0 < cross (H.n 0) z := step 2
  by_cases h : 0 ≤ cross (H.n 0) z
  · have a := s0 h; have b := s1 a.le; have c := s2 b.le
    linarith [mul_pos g1 c, mul_pos g2 a, mul_pos g0 b]
  · have b : cross (H.n 2) z < 0 := not_le.mp fun q => h (s2 q).le
    have a : cross (H.n 1) z < 0 := not_le.mp fun q => not_le.mpr b (s1 q).le
    linarith [mul_neg_of_pos_of_neg g1 (not_le.mp h), mul_neg_of_pos_of_neg g2 a, mul_neg_of_pos_of_neg g0 b]

theorem cone_coord (i : Fin 3) (z : ℝ × ℝ) : z = (cross z (H.n (i + 1)) / H.g i) • H.n i + (cross (H.n i) z / H.g i) • H.n (i + 1) := by
  have g := (H.g_pos i).ne'
  rw [← H.cross_next] at g ⊢
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> unfold cross <;> ring

/-- **The four pieces fill the hexagon.** -/
theorem hexagon_eq : H.frame.hexagon = H.region := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, r, v⟩ | ⟨r, v⟩, rfl⟩
    · exact H.trap_region i r v
    · exact H.bary_region (Frame.tri_simplex r v)
  intro z hz
  obtain ⟨i, h1, h2⟩ := H.cone_cover z
  have g := H.g_pos
  have e := H.cone_coord i z
  set a := cross z (H.n (i + 1)) / H.g i with ha
  set b := cross (H.n i) z / H.g i with hb
  have a0 : 0 ≤ a := div_nonneg h2 (g i).le
  have b0 : 0 ≤ b := div_nonneg h1 (g i).le
  have k := H.frame.k_pos; have kh := H.frame.k_lt
  have top : a + b ≤ H.frame.h := by
    rw [ha, hb, ← add_div, div_le_iff₀ (g i), add_comm]; exact (hz i).2
  rcases le_or_gt (a + b) H.frame.k with q | q
  · -- the middle triangle, with a multiple of the relation between the normals
    set G := H.g i + H.g (i + 1) + H.g (i + 2) with hG
    have G0 : 0 < G := add_pos (add_pos (g _) (g _)) (g _)
    set t := (H.frame.k - a - b) / G with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) G0.le
    have tG : t * G = H.frame.k - a - b := div_mul_cancel₀ _ G0.ne'
    have rel : H.g (i + 1) • H.n i + H.g (i + 2) • H.n (i + 1) + H.g i • H.n (i + 2) = 0 := by
      have f1 := H.cross_next (i + 1); have f2 := H.cross_next (i + 2)
      rw [(add_three i).1] at f1; rw [(add_three i).2.1] at f2
      rw [← f1, ← f2, ← H.cross_next i]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] <;> unfold cross <;> ring
    let c : Fin 3 → ℝ := fun j => (if j = i then a + t * H.g (i + 1) else if j = i + 1 then b + t * H.g (i + 2) else t * H.g i) / H.frame.k
    have c0 : c i = (a + t * H.g (i + 1)) / H.frame.k ∧ c (i + 1) = (b + t * H.g (i + 2)) / H.frame.k ∧ c (i + 2) = t * H.g i / H.frame.k := by
      refine ⟨by simp [c], ?_, ?_⟩ <;> fin_cases i <;> simp [c]
    have sc : Frame.Simplex c := by
      constructor
      · intro j
        have p1 := mul_nonneg t0 (g (i + 1)).le; have p2 := mul_nonneg t0 (g (i + 2)).le; have p3 := mul_nonneg t0 (g i).le
        refine div_nonneg ?_ k.le
        split_ifs <;> linarith
      · rw [← Frame.rot c i, c0.1, c0.2.1, c0.2.2, ← add_div, ← add_div, div_eq_one_iff_eq k.ne']; linear_combination tG
    have : z = H.frame.bary c := by
      rw [H.frame.bary_rot c i, c0.1, c0.2.1, c0.2.2, mul_div_cancel₀ _ k.ne', mul_div_cancel₀ _ k.ne', mul_div_cancel₀ _ k.ne']
      change z = (a + t * H.g (i + 1)) • H.n i + (b + t * H.g (i + 2)) • H.n (i + 1) + (t * H.g i) • H.n (i + 2)
      calc z = a • H.n i + b • H.n (i + 1) + t • (H.g (i + 1) • H.n i + H.g (i + 2) • H.n (i + 1) + H.g i • H.n (i + 2)) := by rw [rel, smul_zero, add_zero]; exact e
        _ = _ := by module
    rw [this]; exact H.bary_mem sc
  · -- a trapezoid: the sum gives `v`, the intermediate value theorem gives `r`
    have hk : 0 < H.frame.h - H.frame.k := sub_pos.mpr kh
    set v := (H.frame.h - (a + b)) / (H.frame.h - H.frame.k) with hv
    have v0 : 0 ≤ v := div_nonneg (by linarith) hk.le
    have v1 : v ≤ 1 := by rw [hv, div_le_one hk]; linarith
    have vs : (1 - v) * H.frame.h + v * H.frame.k = a + b := by
      have : v * (H.frame.h - H.frame.k) = H.frame.h - (a + b) := div_mul_cancel₀ _ hk.ne'
      linear_combination -this
    have s0 := H.frame.ab_sum i 0 v; have s1 := H.frame.ab_sum i 1 v
    have S := H.seam i v
    change dot _ (H.frame.α i 0 v • H.n i + H.frame.β i 0 v • H.n (i + 1)) = _ ∧ dot _ (H.frame.α i 1 v • H.n i + H.frame.β i 1 v • H.n (i + 1)) = _ at S
    rw [(H.dot_cone i _ _).1, (H.dot_cone i _ _).2, s0, s1, vs] at S
    have z0 := (hz i).1; have z1 := (hz (i + 1)).1
    rw [e, (H.dot_cone i a b).1] at z0; rw [e, (H.dot_cone i a b).2] at z1
    have x0 : 0 < H.x i / 2 := by linarith [H.x_gt i]
    have l0 : a ≤ H.frame.α i 0 v := le_of_mul_le_mul_right (by linarith [S.1]) x0
    have l1 : b ≤ H.frame.β i 1 v := le_of_mul_le_mul_right (by linarith [S.2]) x0
    have co : Continuous fun r => H.frame.α i r v := by have := H.frame.p_cont i; unfold Frame.α; fun_prop
    obtain ⟨r, hr, er⟩ := intermediate_value_Icc' zero_le_one co.continuousOn ⟨by linarith, l0⟩
    refine ⟨.inl (i, ⟨r, hr⟩, ⟨v, v0, v1⟩), ?_⟩
    change H.frame.α i r v • H.n i + H.frame.β i r v • H.n (i + 1) = z
    have er' : H.frame.α i r v = a := er
    have eb : H.frame.β i r v = b := by linarith [H.frame.ab_sum i r v]
    rw [er', eb]; exact e.symm

end HalfLengths

/-! ## The density -/

/-- The metric of the Klein disk. -/
def gram (z u v : ℝ × ℝ) : ℝ := dot u v / (1 - dot z z) + dot z u * dot z v / (1 - dot z z) ^ 2

theorem gram_det {z : ℝ × ℝ} (hz : dot z z < 1) (u v : ℝ × ℝ) :
    gram z u u * gram z v v - gram z u v ^ 2 = cross u v ^ 2 / (1 - dot z z) ^ 3 := by
  have h : 1 - dot z z ≠ 0 := (sub_pos.mpr hz).ne'
  have L : dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := by simp only [dot, cross]; ring
  have M : dot u u * dot z v ^ 2 + dot v v * dot z u ^ 2 - 2 * dot u v * dot z u * dot z v = dot z z * cross u v ^ 2 := by simp only [dot, cross]; ring
  unfold gram; field_simp
  linear_combination (1 - dot z z) ^ 2 * L + (1 - dot z z) * M

/-- `tr(C_l G_B) - 2 J_B` is `4 J_B` times the distortion of `A = Q P⁻¹`. The columns of `P` and `Q` are the two frame vectors in orthonormal
coordinates at the two metrics, `G_B = PᵀP`, `G_l = QᵀQ`, `C_l = J_l G_l⁻¹`. The common factor `1 / J_B` of `A` cancels in the distortion. -/
theorem density {p q r s p' q' r' s' J J' a b c d : ℝ} (hJ : J = p * s - q * r) (hJ' : J' = p' * s' - q' * r') (h : 0 < J) (h' : 0 < J')
    (ha : a = (p' * s - q' * r) / J) (hb : b = (q' * p - p' * q) / J) (hc : c = (r' * s - s' * r) / J) (hd : d = (s' * p - r' * q) / J) :
    ((q' ^ 2 + s' ^ 2) * (p ^ 2 + r ^ 2) - 2 * (p' * q' + r' * s') * (p * q + r * s) + (p' ^ 2 + r' ^ 2) * (q ^ 2 + s ^ 2)) / J' - 2 * J
      = 4 * ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (a * d - b * c)) / (4 * (a * d - b * c))) * J := by
  have e : a * d - b * c = J' / J := by
    rw [ha, hb, hc, hd]; field_simp; rw [hJ, hJ']; ring
  have f : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = ((q' ^ 2 + s' ^ 2) * (p ^ 2 + r ^ 2) - 2 * (p' * q' + r' * s') * (p * q + r * s) + (p' ^ 2 + r' ^ 2) * (q ^ 2 + s ^ 2)) / J ^ 2 := by
    rw [ha, hb, hc, hd]; field_simp; ring
  rw [e, f]; field_simp

/-- The form of the length energy in the finite comparison: for `C = J G⁻¹` with entries `G₂₂ / J, -G₁₂ / J, G₁₁ / J` at both metrics,
`-det (C_l - C_B) J_B` is the same density. -/
theorem density_det {E F G E' F' G' J J' : ℝ} (h : 0 < J) (h' : 0 < J') (hJ : J ^ 2 = E * G - F ^ 2) (hJ' : J' ^ 2 = E' * G' - F' ^ 2) :
    -((G' / J' - G / J) * (E' / J' - E / J) - (-F' / J' - -F / J) ^ 2) * J = (G' * E - 2 * F' * F + E' * G) / J' - 2 * J := by
  field_simp
  linear_combination J ^ 2 * hJ' + J' ^ 2 * hJ

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.Frame.map_eq_iff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.Frame.lengthMap_apply
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.frame
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.mink_N
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.mink_cuff
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.cuff_proj
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.seam
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.hexagon_disk
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.trap_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.tri_deriv
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.gram_det
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.density
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.density_det
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.hexagon_eq
