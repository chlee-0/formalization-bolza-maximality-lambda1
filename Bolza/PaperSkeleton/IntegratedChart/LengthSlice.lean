/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthFiniteEnergy
import Bolza.KYBall.KYNativeZQuadrature
import Bolza.ThinPartVertexJoukowski
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Analytic slices of the length energy. For one piece the integrand `Program.q` has the extension `qC` in complex columns; one bound of the columns, of
`Re (1 - Z·Z)` and of the determinant gives a bound of `qC`. Then the two slices of the triangle on the ellipse of `ρ = 2`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Set Complex KYBall.KYNativeZQuadrature ThinPartVertexJoukowski ThinPartEllipseDomain SurfaceTheta.DoubleTrial.KleinDensity

/-! ## Complex columns -/

def dotC (p q : ℂ × ℂ) : ℂ := p.1 * q.1 + p.2 * q.2
def crossC (p q : ℂ × ℂ) : ℂ := p.1 * q.2 - p.2 * q.1
/-- The square of the hermitian length. -/
def nsq (p : ℂ × ℂ) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
def up (p : ℝ × ℝ) : ℂ × ℂ := (p.1, p.2)
/-- The square root in the right half-plane. -/
def rt (w : ℂ) : ℂ := w ^ (2⁻¹ : ℂ)

/-- The point `z` and the columns `u`, `v` of one piece. -/
structure Cols where
  z : ℂ × ℂ
  u : ℂ × ℂ
  v : ℂ × ℂ

namespace Cols
variable (A B : Cols)
def W : ℂ := 1 - dotC A.z A.z
def D : ℂ := crossC A.u A.v
/-- The Klein metric. -/
def g (p q : ℂ × ℂ) : ℂ := dotC p q / A.W + dotC A.z p * dotC A.z q / A.W ^ 2
/-- The Klein metric divided by the area density, after cancellation. -/
def c (p q : ℂ × ℂ) : ℂ := (dotC p q * rt A.W + dotC A.z p * dotC A.z q / rt A.W) / A.D
def j : ℂ := A.D / (A.W * rt A.W)
/-- `ω (tr (C_A G_B) - 2 J_B)` -/
def q (ω : ℂ) : ℂ := ω * (A.c A.v A.v * B.g B.u B.u - 2 * A.c A.u A.v * B.g B.u B.v + A.c A.u A.u * B.g B.v B.v - 2 * B.j)
end Cols

theorem rt_real {x : ℝ} (hx : 0 ≤ x) : rt (x : ℂ) = (√x : ℂ) := by
  rw [rt, Real.sqrt_eq_rpow, ofReal_cpow hx]; norm_num

theorem rt_sq (w : ℂ) : rt w ^ 2 = w := cpow_nat_inv_pow w two_ne_zero

theorem norm_rt (w : ℂ) : ‖rt w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, rt_sq]

theorem dotC_up (p q : ℝ × ℝ) : dotC (up p) (up q) = (dot p q : ℂ) := by simp only [dotC, up, dot]; push_cast; ring
theorem crossC_up (p q : ℝ × ℝ) : crossC (up p) (up q) = (cross p q : ℂ) := by simp only [crossC, up, cross]; push_cast; ring

namespace HalfLengths
variable (H : HalfLengths)

def cols (s : Option (Fin 3)) (x : ℝ × ℝ) : Cols := ⟨up (H.Z s x), up (H.X s x), up (H.Y s x)⟩

theorem cols_W (s x) : (H.cols s x).W = (d (H.Z s x) : ℂ) := by
  simp only [Cols.W, cols, dotC_up]; rw [d_eq]; push_cast; ring

theorem cols_g (s x) (p q : ℝ × ℝ) : (H.cols s x).g (up p) (up q) = (H.G s x p q : ℂ) := by
  rw [Cols.g, cols_W, G, gram, ← d_eq]; simp only [cols, dotC_up]; push_cast; ring

theorem cols_j (s) {x : ℝ × ℝ} (hx : x ∈ closedSq) : (H.cols s x).j = (H.J s x : ℂ) := by
  rw [Cols.j, cols_W, rt_real (H.Z_d s hx).le, J]; simp only [cols, Cols.D, crossC_up]; push_cast; ring

theorem cols_c (s) {x : ℝ × ℝ} (hx : x ∈ closedSq) (p q : ℝ × ℝ) : (H.cols s x).c (up p) (up q) = (H.G s x p q / H.J s x : ℝ) := by
  have hd := H.Z_d s hx; have sd := Real.sqrt_pos.mpr hd; have sq := Real.sq_sqrt hd.le; have k := (H.cross_pos s hx.2.1 hx.2.2).ne'
  have e : H.G s x p q / H.J s x = (dot p q * √(d (H.Z s x)) + dot (H.Z s x) p * dot (H.Z s x) q / √(d (H.Z s x))) / cross (H.X s x) (H.Y s x) := by
    rw [G, gram, ← d_eq, J]
    generalize √(d (H.Z s x)) = w at *; rw [← sq]
    have := sd.ne'; field_simp
  rw [Cols.c, cols_W, rt_real hd.le, e]; simp only [cols, Cols.D, crossC_up, dotC_up]; push_cast; ring

/-- On the real square the extension is the integrand of the program. -/
theorem cols_q (s) {x : ℝ × ℝ} (hx : x ∈ closedSq) : (H.cols s x).q (bolza.cols s x) (ω s x) = (Program.q H.len s x : ℂ) := by
  have a := H.cols_c s hx; have b := bolza.cols_g s x
  rw [Cols.q, bolza.cols_j s hx, program_q H s hx, num]
  change _ * ((H.cols s x).c (up _) (up _) * (bolza.cols s x).g (up _) (up _) - 2 * (H.cols s x).c (up _) (up _) * (bolza.cols s x).g (up _) (up _) +
    (H.cols s x).c (up _) (up _) * (bolza.cols s x).g (up _) (up _) - _) = _
  rw [a, a, a, b, b, b]; push_cast; ring
end HalfLengths

/-! ## Analyticity -/

theorem analytic_dotC {p q : ℂ → ℂ × ℂ} {w : ℂ} (hp : AnalyticAt ℂ p w) (hq : AnalyticAt ℂ q w) : AnalyticAt ℂ (fun t => dotC (p t) (q t)) w :=
  ((analyticAt_fst.comp hp).mul (analyticAt_fst.comp hq)).add ((analyticAt_snd.comp hp).mul (analyticAt_snd.comp hq))
theorem analytic_crossC {p q : ℂ → ℂ × ℂ} {w : ℂ} (hp : AnalyticAt ℂ p w) (hq : AnalyticAt ℂ q w) : AnalyticAt ℂ (fun t => crossC (p t) (q t)) w :=
  ((analyticAt_fst.comp hp).mul (analyticAt_snd.comp hq)).sub ((analyticAt_snd.comp hp).mul (analyticAt_fst.comp hq))

/-- The columns are analytic at `w`. -/
def Cols.Analytic (A : ℂ → Cols) (w : ℂ) : Prop :=
  AnalyticAt ℂ (fun t => (A t).z) w ∧ AnalyticAt ℂ (fun t => (A t).u) w ∧ AnalyticAt ℂ (fun t => (A t).v) w

theorem ne_of_re {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun e => by rw [e, zero_re] at h; exact lt_irrefl _ h

theorem rt_ne {z : ℂ} (h : 0 < z.re) : rt z ≠ 0 := fun e => ne_of_re h (by rw [← rt_sq z, e]; ring)

theorem analytic_q {A B : ℂ → Cols} {ω : ℂ → ℂ} {w : ℂ} (hω : AnalyticAt ℂ ω w) (hA : Cols.Analytic A w) (hB : Cols.Analytic B w)
    (wA : 0 < (A w).W.re) (wB : 0 < (B w).W.re) (dA : (A w).D ≠ 0) : AnalyticAt ℂ (fun t => (A t).q (B t) (ω t)) w := by
  have W {C : ℂ → Cols} (h : Cols.Analytic C w) : AnalyticAt ℂ (fun t => (C t).W) w := analyticAt_const.sub (analytic_dotC h.1 h.1)
  have R {C : ℂ → Cols} (h : Cols.Analytic C w) (p : 0 < (C w).W.re) : AnalyticAt ℂ (fun t => rt (C t).W) w :=
    (W h).cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl p))
  have D {C : ℂ → Cols} (h : Cols.Analytic C w) : AnalyticAt ℂ (fun t => (C t).D) w := analytic_crossC h.2.1 h.2.2
  have c {p q : ℂ → ℂ × ℂ} (hp : AnalyticAt ℂ p w) (hq : AnalyticAt ℂ q w) : AnalyticAt ℂ (fun t => (A t).c (p t) (q t)) w :=
    (((analytic_dotC hp hq).mul (R hA wA)).add (((analytic_dotC hA.1 hp).mul (analytic_dotC hA.1 hq)).div (R hA wA) (rt_ne wA))).div (D hA) dA
  have g {p q : ℂ → ℂ × ℂ} (hp : AnalyticAt ℂ p w) (hq : AnalyticAt ℂ q w) : AnalyticAt ℂ (fun t => (B t).g (p t) (q t)) w :=
    ((analytic_dotC hp hq).div (W hB) (ne_of_re wB)).add (((analytic_dotC hB.1 hp).mul (analytic_dotC hB.1 hq)).div ((W hB).pow 2) (pow_ne_zero 2 (ne_of_re wB)))
  have j : AnalyticAt ℂ (fun t => (B t).j) w := (D hB).div ((W hB).mul (R hB wB)) (mul_ne_zero (ne_of_re wB) (rt_ne wB))
  exact hω.mul ((((c hA.2.2 hA.2.2).mul (g hB.2.1 hB.2.1)).sub ((analyticAt_const.mul (c hA.2.1 hA.2.2)).mul (g hB.2.1 hB.2.2))).add
    ((c hA.2.1 hA.2.1).mul (g hB.2.2 hB.2.2)) |>.sub (analyticAt_const.mul j))

/-! ## Bounds -/

theorem nsq_nonneg (p : ℂ × ℂ) : 0 ≤ nsq p := by unfold nsq; positivity

theorem dotC_sq (p q : ℂ × ℂ) : ‖dotC p q‖ ^ 2 ≤ nsq p * nsq q := by
  have h : ‖dotC p q‖ ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  unfold nsq; nlinarith [sq_nonneg (‖p.1‖ * ‖q.2‖ - ‖p.2‖ * ‖q.1‖)]

theorem crossC_sq (p q : ℂ × ℂ) : ‖crossC p q‖ ^ 2 ≤ nsq p * nsq q := by
  have h : ‖crossC p q‖ ≤ ‖p.1‖ * ‖q.2‖ + ‖p.2‖ * ‖q.1‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  unfold nsq; nlinarith [sq_nonneg (‖p.1‖ * ‖q.1‖ - ‖p.2‖ * ‖q.2‖)]

theorem dotC_le {p q : ℂ × ℂ} {n : ℝ} (hp : nsq p ≤ n) (hq : nsq q ≤ n) : ‖dotC p q‖ ≤ n :=
  abs_le_of_sq_le_sq' ((dotC_sq p q).trans ((mul_le_mul hp hq (nsq_nonneg q) ((nsq_nonneg p).trans hp)).trans_eq (by ring))) ((nsq_nonneg p).trans hp) |>.2

theorem crossC_le {p q : ℂ × ℂ} {n : ℝ} (hp : nsq p ≤ n) (hq : nsq q ≤ n) : ‖crossC p q‖ ≤ n :=
  abs_le_of_sq_le_sq' ((crossC_sq p q).trans ((mul_le_mul hp hq (nsq_nonneg q) ((nsq_nonneg p).trans hp)).trans_eq (by ring))) ((nsq_nonneg p).trans hp) |>.2

theorem dotC_two {z p q : ℂ × ℂ} {m n : ℝ} (hz : nsq z ≤ m) (hp : nsq p ≤ n) (hq : nsq q ≤ n) : ‖dotC z p * dotC z q‖ ≤ m * n := by
  have m0 := (nsq_nonneg z).trans hz; have n0 := (nsq_nonneg p).trans hp
  have a := (dotC_sq z p).trans (mul_le_mul hz hp (nsq_nonneg p) m0); have b := (dotC_sq z q).trans (mul_le_mul hz hq (nsq_nonneg q) m0)
  rw [norm_mul]; nlinarith [sq_nonneg (‖dotC z p‖ - ‖dotC z q‖)]

/-- The bounds of one set of columns: `m` for the point, `n` for the columns, `e²` below `Re W`, `s²` above `|W|`. -/
structure Cols.Bounds (A : Cols) (m n e s : ℝ) : Prop where
  z : nsq A.z ≤ m
  u : nsq A.u ≤ n
  v : nsq A.v ≤ n
  low : e ^ 2 ≤ A.W.re
  high : 1 + m ≤ s ^ 2

namespace Cols.Bounds
variable {A B : Cols} {m n e s m' n' e' s' : ℝ}

theorem rt_low (h : A.Bounds m n e s) : e ≤ ‖rt A.W‖ :=
  (abs_le_of_sq_le_sq' ((h.low.trans (re_le_norm _)).trans_eq (norm_rt _).symm) (norm_nonneg _)).2

theorem rt_high (h : A.Bounds m n e s) (hs : 0 ≤ s) : ‖rt A.W‖ ≤ s := by
  refine (abs_le_of_sq_le_sq' ?_ hs).2
  rw [norm_rt]
  exact ((norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_right (dotC_le h.z h.z) 1)).trans h.high

theorem c_le (h : A.Bounds m n e s) (he : 0 < e) (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hD : δ ≤ ‖A.D‖) {p q : ℂ × ℂ} (hp : nsq p ≤ n) (hq : nsq q ≤ n) :
    ‖A.c p q‖ ≤ n * (s + m / e) / δ := by
  have n0 := (nsq_nonneg p).trans hp; have m0 := (nsq_nonneg _).trans h.z
  have r := h.rt_low
  rw [Cols.c, norm_div]
  refine div_le_div₀ (by positivity) ((norm_add_le _ _).trans ?_) hδ hD
  rw [norm_mul, norm_div, mul_add, ← mul_div_assoc, mul_comm n m]
  exact add_le_add (mul_le_mul (dotC_le hp hq) (h.rt_high hs) (norm_nonneg _) n0) (div_le_div₀ (by positivity) (dotC_two h.z hp hq) he r)

theorem W_low (h : A.Bounds m n e s) : e ^ 2 ≤ ‖A.W‖ := h.low.trans (re_le_norm _)

theorem g_le (h : A.Bounds m n e s) (he : 0 < e) {p q : ℂ × ℂ} (hp : nsq p ≤ n) (hq : nsq q ≤ n) : ‖A.g p q‖ ≤ n * (1 / e ^ 2 + m / e ^ 4) := by
  have n0 := (nsq_nonneg p).trans hp; have m0 := (nsq_nonneg _).trans h.z
  have w := h.W_low; have e2 : 0 < e ^ 2 := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, mul_add, mul_one_div, ← mul_div_assoc, mul_comm n m, show e ^ 4 = (e ^ 2) ^ 2 by ring]
  exact add_le_add (div_le_div₀ n0 (dotC_le hp hq) e2 w) (div_le_div₀ (by positivity) (dotC_two h.z hp hq) (by positivity) (pow_le_pow_left₀ e2.le w 2))

theorem j_le (h : A.Bounds m n e s) (he : 0 < e) : ‖A.j‖ ≤ n / e ^ 3 := by
  have n0 := (nsq_nonneg _).trans h.u
  rw [Cols.j, norm_div, norm_mul, show e ^ 3 = e ^ 2 * e by ring]
  exact div_le_div₀ n0 (crossC_le h.u h.v) (by positivity) (mul_le_mul h.W_low h.rt_low he.le (norm_nonneg _))

/-- The bound of the extension. -/
theorem q_le (h : A.Bounds m n e s) (h' : B.Bounds m' n' e' s') (he : 0 < e) (hs : 0 ≤ s) (he' : 0 < e') {δ o : ℝ} (hδ : 0 < δ) (hD : δ ≤ ‖A.D‖)
    {ω : ℂ} (hω : ‖ω‖ ≤ o) : ‖A.q B ω‖ ≤ o * (4 * (n * (s + m / e) / δ) * (n' * (1 / e' ^ 2 + m' / e' ^ 4)) + 2 * (n' / e' ^ 3)) := by
  have c {p q : ℂ × ℂ} (hp : nsq p ≤ n) (hq : nsq q ≤ n) := h.c_le he hs hδ hD hp hq
  have g {p q : ℂ × ℂ} (hp : nsq p ≤ n') (hq : nsq q ≤ n') := h'.g_le he' hp hq
  set P := n * (s + m / e) / δ; set Q := n' * (1 / e' ^ 2 + m' / e' ^ 4)
  have P0 : 0 ≤ P := (norm_nonneg _).trans (c h.u h.u)
  have t {a b : ℂ} (ha : ‖a‖ ≤ P) (hb : ‖b‖ ≤ Q) : ‖a * b‖ ≤ P * Q := by rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) P0
  rw [Cols.q, norm_mul]
  refine mul_le_mul hω ?_ (norm_nonneg _) ((norm_nonneg _).trans hω)
  have t1 := t (c h.v h.v) (g h'.u h'.u); have t2 := t (c h.u h.v) (g h'.u h'.v); have t3 := t (c h.u h.u) (g h'.v h'.v); have t4 := h'.j_le he'
  have two : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine (norm_sub_le _ _).trans ?_
  have r1 := norm_add_le (A.c A.v A.v * B.g B.u B.u - 2 * A.c A.u A.v * B.g B.u B.v) (A.c A.u A.u * B.g B.v B.v)
  have r2 := norm_sub_le (A.c A.v A.v * B.g B.u B.u) (2 * A.c A.u A.v * B.g B.u B.v)
  rw [mul_assoc (2 : ℂ), norm_mul (2 : ℂ), two] at r2
  rw [norm_mul (2 : ℂ) B.j, two]
  rw [mul_assoc (2 : ℂ)] at r1 ⊢
  linarith
end Cols.Bounds

/-! ## The ellipse with `ρ = 2` -/

/-- The sum of the distances to the foci is at most `5/4`; real parts of `z`, `z (1 - z)` and `z²`. -/
theorem ellipse_two {z : ℂ} (hz : z ∈ ellipse 0 1 2) : ‖z‖ + ‖1 - z‖ ≤ 5 / 4 ∧ ‖z‖ ≤ 9 / 8 ∧ -(1 / 8) ≤ z.re ∧ z.re ≤ 9 / 8 ∧
    -(9 / 64) ≤ (z * (1 - z)).re ∧ -(3 / 40) ≤ (z ^ 2).re := by
  obtain ⟨x, y, h, hx, hy⟩ := hz
  have hx : z.re = 1 / 2 + 5 / 8 * x := by rw [hx, major]; norm_num
  have hy : z.im = 3 / 8 * y := by rw [hy, minor]; norm_num
  have x1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have x2 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have a : ‖z‖ ≤ 5 / 8 + x / 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    rw [← normSq_eq_norm_sq, normSq_apply, hx, hy]; nlinarith
  have b : ‖1 - z‖ ≤ 5 / 8 - x / 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im]; rw [hx, hy]; nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · simp only [mul_re, sub_re, sub_im, one_re, one_im]; rw [hx, hy]; nlinarith [sq_nonneg y]
  · rw [pow_two, mul_re, hx, hy]; nlinarith [sq_nonneg (x + 10 / 17)]

/-- A slice from an extension on the ellipse. -/
def sliceOf {f : ℝ → ℝ} {M : ℝ} (F : ℂ → ℂ) (h : ∀ x ∈ Icc (0 : ℝ) 1, F x = (f x : ℂ)) (a : ∀ z ∈ ellipse 0 1 2, AnalyticAt ℂ F z)
    (b : ∀ z ∈ ellipse 0 1 2, ‖F z‖ ≤ M) : Slice f 2 M where
  extension := F
  real_trace x hx := by rw [h x hx, ofReal_re]
  analytic_pullback := pullback_analytic F 0 1 2 zero_lt_one one_lt_two a
  boundary_bound z hz := by
    have hz : ‖z‖ = 2 := by simpa using hz
    exact b _ (map_mem 0 1 2 zero_lt_one one_lt_two z ⟨by rw [hz]; norm_num, hz.le⟩)

/-! ## The triangle -/

namespace HalfLengths
variable (H : HalfLengths)

theorem T_le : H.T ≤ 8 / 3 := by
  have a := H.x_gt 0; have b := H.x_gt 1; have c := H.x_gt 2; have a' := H.x_lt 0; have b' := H.x_lt 1; have c' := H.x_lt 2
  rw [T, div_le_iff₀ H.Δ_pos]; unfold Δ
  nlinarith [mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) (sub_pos.mpr c'), mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b')) (sub_pos.mpr c),
    mul_pos (mul_pos (sub_pos.mpr a') (sub_pos.mpr b)) (sub_pos.mpr c), mul_pos (sub_pos.mpr a) (sub_pos.mpr a'), mul_pos (sub_pos.mpr b) (sub_pos.mpr b'),
    mul_pos (sub_pos.mpr c) (sub_pos.mpr c'), mul_pos (sub_pos.mpr a) (sub_pos.mpr b), mul_pos (sub_pos.mpr b) (sub_pos.mpr c), mul_pos (sub_pos.mpr a) (sub_pos.mpr c),
    mul_pos (sub_pos.mpr a') (sub_pos.mpr b'), mul_pos (sub_pos.mpr b') (sub_pos.mpr c'), mul_pos (sub_pos.mpr a') (sub_pos.mpr c')]

theorem Δ_ge : 48 ≤ H.Δ := by
  have a := H.x_gt 0; have b := H.x_gt 1; have c := H.x_gt 2; have a' := H.x_lt 0; have b' := H.x_lt 1; have c' := H.x_lt 2
  unfold Δ
  nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr a'), mul_pos (sub_pos.mpr b) (sub_pos.mpr b'), mul_pos (sub_pos.mpr c) (sub_pos.mpr c'),
    mul_pos (sub_pos.mpr a) (sub_pos.mpr b), mul_pos (sub_pos.mpr b) (sub_pos.mpr c), mul_pos (sub_pos.mpr a) (sub_pos.mpr c)]

theorem T_ge : 4 / 3 ≤ H.T := by
  have a := H.x_gt 0; have b := H.x_gt 1; have c := H.x_gt 2
  rw [T, le_div_iff₀ H.Δ_pos]; unfold Δ
  nlinarith [mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) (sub_pos.mpr c), mul_pos (sub_pos.mpr a) (sub_pos.mpr b), mul_pos (sub_pos.mpr b) (sub_pos.mpr c),
    mul_pos (sub_pos.mpr a) (sub_pos.mpr c), sq_nonneg (H.x 0 - H.x 1), sq_nonneg (H.x 1 - H.x 2), sq_nonneg (H.x 2 - H.x 0)]

/-- A combination of the three normals with complex coefficients. -/
def comb (c : Fin 3 → ℂ) : ℂ × ℂ := (∑ i, c i * (H.n i).1, ∑ i, c i * (H.n i).2)

theorem comb_nsq (c : Fin 3 → ℂ) {s : ℝ} (hs : ∑ i, ‖c i‖ ≤ s) : nsq (H.comb c) ≤ 2 * H.T * s ^ 2 := by
  have t := H.T_pos
  have n (i) : |(H.n i).1| ≤ √H.T ∧ |(H.n i).2| ≤ √H.T := by
    have e := H.dot_self i; simp only [dot] at e
    constructor <;> refine Real.abs_le_sqrt ?_ <;> nlinarith [mul_self_nonneg (H.n i).1, mul_self_nonneg (H.n i).2]
  have k (f : Fin 3 → ℝ) (hf : ∀ i, |f i| ≤ √H.T) : ‖∑ i, c i * (f i : ℂ)‖ ^ 2 ≤ H.T * s ^ 2 := by
    have : ‖∑ i, c i * (f i : ℂ)‖ ≤ √H.T * s := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))))
      rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt t.le]
  have a := k _ fun i => (n i).1; have b := k _ fun i => (n i).2
  unfold nsq comb; linarith

theorem comb_dot (c : Fin 3 → ℂ) : dotC (H.comb c) (H.comb c) =
    H.T * (c 0 + c 1 + c 2) ^ 2 - (c 0 * c 1 * H.x 0 + c 1 * c 2 * H.x 1 + c 2 * c 0 * H.x 2) := by
  have s0 := H.dot_self 0; have s1 := H.dot_self 1; have s2 := H.dot_self 2
  have d0 : dot (H.n 0) (H.n 1) = _ := H.dot_next 0
  have d1 : dot (H.n 1) (H.n 2) = _ := H.dot_next 1
  have d2 : dot (H.n 2) (H.n 0) = _ := H.dot_next 2
  simp only [dot] at *
  have s0 := congrArg (ofReal : ℝ → ℂ) s0; have s1 := congrArg (ofReal : ℝ → ℂ) s1; have s2 := congrArg (ofReal : ℝ → ℂ) s2
  have d0 := congrArg (ofReal : ℝ → ℂ) d0; have d1 := congrArg (ofReal : ℝ → ℂ) d1; have d2 := congrArg (ofReal : ℝ → ℂ) d2
  push_cast at s0 s1 s2 d0 d1 d2
  simp only [dotC, comb, Fin.sum_univ_three]
  linear_combination c 0 ^ 2 * s0 + c 1 ^ 2 * s1 + c 2 ^ 2 * s2 + 2 * c 0 * c 1 * d0 + 2 * c 1 * c 2 * d1 + 2 * c 2 * c 0 * d2

theorem comb_analytic {c : ℂ → Fin 3 → ℂ} {w : ℂ} (h : ∀ i, AnalyticAt ℂ (fun t => c t i) w) : AnalyticAt ℂ (fun t => H.comb (c t)) w :=
  (Finset.analyticAt_fun_sum _ fun i _ => (h i).mul analyticAt_const).prod (Finset.analyticAt_fun_sum _ fun i _ => (h i).mul analyticAt_const)

/-- The columns of the triangle for complex parameters. -/
def tri (r v : ℂ) : Cols where
  z := H.comb fun i => H.frame.k * ![1 - r, r * (1 - v), r * v] i
  u := H.comb fun i => H.frame.k * ![-1, 1 - v, v] i
  v := H.comb fun i => H.frame.k * ![0, -1, 1] i

theorem tri_real (r v : ℝ) : H.tri r v = H.cols none (r, v) := by
  simp only [tri, cols, comb, up, Z, X, Y, Frame.tri, Frame.bary, Fin.sum_univ_three, show H.frame.n = H.n from rfl]
  congr 1 <;> ext <;> simp

theorem k_sq : H.frame.k ^ 2 * H.T ^ 2 = H.T - 1 := by
  rw [← mul_pow, H.kT, H.τ_sq]

theorem tri_W (r v : ℂ) : (H.tri r v).W = (1 / H.T : ℝ) + (H.frame.k ^ 2 : ℝ) * (r * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1) := by
  have k : ((H.frame.k ^ 2 : ℝ) : ℂ) * H.T = 1 - (1 / H.T : ℝ) := by
    have : H.frame.k ^ 2 * H.T = 1 - 1 / H.T := by have := H.T_pos.ne'; field_simp; linear_combination H.k_sq
    exact_mod_cast this
  rw [Cols.W, tri, comb_dot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast at k ⊢; linear_combination -k

theorem tri_D (r v : ℂ) : (H.tri r v).D = (H.frame.k ^ 2 * (H.g 0 + H.g 1 + H.g 2) : ℝ) := by
  have c0 : cross (H.n 0) (H.n 1) = _ := H.cross_next 0
  have c1 : cross (H.n 1) (H.n 2) = _ := H.cross_next 1
  have c2 : cross (H.n 2) (H.n 0) = _ := H.cross_next 2
  rw [← c0, ← c1, ← c2]
  simp only [Cols.D, tri, crossC, comb, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

theorem g_sum : H.g 0 + H.g 1 + H.g 2 = √H.Δ / 2 := by
  have s := Real.sqrt_pos.mpr H.Δ_pos; have q := Real.sq_sqrt H.Δ_pos.le
  have g0 := H.g_mul 0; have g1 := H.g_mul 1; have g2 := H.g_mul 2
  simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at g0 g1 g2
  apply mul_left_cancel₀ (mul_pos two_pos s).ne'
  have : H.Δ = 2 * H.x 0 * H.x 1 + 2 * H.x 1 * H.x 2 + 2 * H.x 2 * H.x 0 - H.x 0 ^ 2 - H.x 1 ^ 2 - H.x 2 ^ 2 := rfl
  linear_combination g0 + g1 + g2 - q - this

theorem k_ge : 3 / 16 ≤ H.frame.k ^ 2 := by
  have t := H.T_ge; have t' := H.T_le; have k := H.k_sq; have p : 0 < H.T ^ 2 := by have := H.T_pos; positivity
  refine le_of_mul_le_mul_right ?_ p
  rw [k]; nlinarith

/-- The determinant of the triangle is real and at least `3/5`. -/
theorem tri_D_ge (r v : ℂ) : 3 / 5 ≤ ‖(H.tri r v).D‖ := by
  rw [tri_D, norm_real, Real.norm_eq_abs, g_sum]
  have s : 32 / 5 ≤ √H.Δ := Real.le_sqrt_of_sq_le (by linarith [H.Δ_ge])
  refine le_trans ?_ (le_abs_self _)
  nlinarith [H.k_ge]

/-- The bound of `Re W` if the two quadratic parts are bounded below. -/
theorem tri_W_ge {r v : ℂ} {b t : ℝ} (hb : -b ≤ (r * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1).re) (ht : H.T ≤ t) {δ : ℝ} (h1 : 1 ≤ b)
    (h0 : 0 ≤ δ) (h : δ * t ^ 2 ≤ t - b * (t - 1)) : δ ≤ (H.tri r v).W.re := by
  have p := H.T_pos; have k := H.k_sq
  rw [tri_W, add_re, ofReal_re, re_ofReal_mul]
  have a := mul_le_mul_of_nonneg_left hb (sq_nonneg H.frame.k)
  refine le_trans ?_ (add_le_add_right a _)
  refine le_of_mul_le_mul_right ?_ (pow_pos p 2)
  have : (1 / H.T + H.frame.k ^ 2 * -b) * H.T ^ 2 = H.T - b * (H.T - 1) := by field_simp; linear_combination -b * k
  rw [this]; nlinarith [mul_nonneg h0 (sq_nonneg H.T), mul_nonneg h0 (sub_nonneg.mpr ht), mul_nonneg h0 p.le]
theorem kT_le : 2 * H.T * H.frame.k ^ 2 ≤ 5 / 4 := by
  have p := H.T_pos; have k := H.k_sq
  refine le_of_mul_le_mul_right ?_ p
  have : 2 * H.T * H.frame.k ^ 2 * H.T = 2 * (H.T - 1) := by linear_combination 2 * k
  rw [this]; linarith [H.T_le]

/-- A combination with the factor `k`. -/
theorem comb_k (c : Fin 3 → ℂ) {s : ℝ} (hs : ‖c 0‖ + ‖c 1‖ + ‖c 2‖ ≤ s) : nsq (H.comb fun i => H.frame.k * c i) ≤ 5 / 4 * s ^ 2 := by
  have k := H.frame.k_pos
  refine (H.comb_nsq _ (s := H.frame.k * s) ?_).trans ?_
  · simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos k, Fin.sum_univ_three]; rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left hs k.le
  · calc 2 * H.T * (H.frame.k * s) ^ 2 = 2 * H.T * H.frame.k ^ 2 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H.kT_le (sq_nonneg s)

theorem tri_bounds {r v : ℂ} (hz : ‖1 - r‖ + ‖r * (1 - v)‖ + ‖r * v‖ ≤ 5 / 4) (hv : ‖1 - v‖ + ‖v‖ ≤ 5 / 4) {t e : ℝ} (ht : H.T ≤ t)
    (hb : -(51 / 40) ≤ (r * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1).re) (h : e ^ 2 * t ^ 2 ≤ t - 51 / 40 * (t - 1)) :
    (H.tri r v).Bounds 2 7 e (7 / 4) := by
  have hz' := H.comb_k (![1 - r, r * (1 - v), r * v] : Fin 3 → ℂ)
    (s := 5 / 4) (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hz)
  have hu' := H.comb_k (![-1, 1 - v, v] : Fin 3 → ℂ) (s := 9 / 4) (by
    change ‖(-1 : ℂ)‖ + ‖1 - v‖ + ‖v‖ ≤ 9 / 4
    rw [norm_neg, norm_one]
    linarith)
  have hv' := H.comb_k (![0, -1, 1] : Fin 3 → ℂ) (s := 2) (by
    change ‖(0 : ℂ)‖ + ‖(-1 : ℂ)‖ + ‖(1 : ℂ)‖ ≤ 2
    rw [norm_zero, norm_neg, norm_one]
    norm_num)
  refine ⟨?_, ?_, ?_, H.tri_W_ge (b := 51 / 40) (r := r) (v := v) hb ht
    (by norm_num) (sq_nonneg e) h, by norm_num⟩
  · simpa only [tri] using hz'.trans (by norm_num : (5 : ℝ) / 4 * (5 / 4) ^ 2 ≤ 2)
  · simpa only [tri] using hu'.trans (by norm_num : (5 : ℝ) / 4 * (9 / 4) ^ 2 ≤ 7)
  · simpa only [tri] using hv'.trans (by norm_num : (5 : ℝ) / 4 * 2 ^ 2 ≤ 7)

theorem bolza_T : bolza.T ≤ 57 / 25 := by
  have c (i) : bolza.x i = 2 * (1 + √2 + 1) := by
    change 2 * (Real.cosh (Real.arcosh (1 + √2)) + 1) = _
    rw [Real.cosh_arcosh (by linarith [Real.sqrt_nonneg 2])]
  have s : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 := Real.sqrt_nonneg 2
  rw [T, div_le_iff₀ bolza.Δ_pos, Δ, c, c, c]
  nlinarith [mul_nonneg s0 s0, mul_nonneg (mul_nonneg s0 s0) (sub_nonneg.mpr s.le), mul_nonneg s0 (sub_nonneg.mpr s.le)]

theorem tri_analytic {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) : Cols.Analytic (fun t => H.tri (r t) (v t)) w := by
  have one : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  refine ⟨H.comb_analytic fun i => analyticAt_const.mul ?_, H.comb_analytic fun i => analyticAt_const.mul ?_, H.comb_analytic fun i => analyticAt_const⟩ <;> fin_cases i
  · exact one.sub hr
  · exact hr.mul (one.sub hv)
  · exact hr.mul hv
  · exact analyticAt_const
  · exact one.sub hv
  · exact hv

/-- The extension of the integrand on the triangle. -/
def triExt (r v : ℂ) : ℂ := (H.tri r v).q (bolza.tri r v) r

theorem triExt_real {r v : ℝ} (hx : (r, v) ∈ closedSq) : H.triExt r v = (Program.q H.len none (r, v) : ℂ) := by
  rw [triExt, tri_real, tri_real]; exact H.cols_q none hx

/-- What both slices need at one point. -/
structure Good (r v : ℂ) : Prop where
  point : ‖1 - r‖ + ‖r * (1 - v)‖ + ‖r * v‖ ≤ 5 / 4
  column : ‖1 - v‖ + ‖v‖ ≤ 5 / 4
  weight : ‖r‖ ≤ 9 / 8
  low : ∀ H : HalfLengths, -(51 / 40) ≤ (r * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1).re

theorem Good.both {r v : ℂ} (h : Good r v) : (H.tri r v).Bounds 2 7 (13 / 50) (7 / 4) ∧ (bolza.tri r v).Bounds 2 7 (7 / 20) (7 / 4) :=
  ⟨H.tri_bounds h.point h.column H.T_le (h.low H) (by norm_num), bolza.tri_bounds h.point h.column bolza_T (h.low bolza) (by norm_num)⟩

theorem triExt_le {r v : ℂ} (h : Good r v) : ‖H.triExt r v‖ ≤ 500000 :=
  ((h.both H).1.q_le (h.both H).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (H.tri_D_ge r v) h.weight).trans (by norm_num)

theorem triExt_analytic {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) (h : Good (r w) (v w)) : AnalyticAt ℂ (fun t => H.triExt (r t) (v t)) w := by
  have a := h.both H
  refine analytic_q hr (H.tri_analytic hr hv) (bolza.tri_analytic hr hv) (lt_of_lt_of_le (by norm_num) a.1.low) (lt_of_lt_of_le (by norm_num) a.2.low) fun e => ?_
  have := H.tri_D_ge (r w) (v w)
  rw [e, norm_zero] at this; norm_num at this

theorem good_r {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Good r v := by
  obtain ⟨a, b, _, _, p, q⟩ := ellipse_two hr
  have n0 : ‖(v : ℂ)‖ = v := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
  have n1 : ‖1 - (v : ℂ)‖ = 1 - v := by rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.2)]
  refine ⟨by rw [norm_mul, norm_mul, n0, n1]; linarith, by rw [n0, n1]; norm_num, b, fun H => ?_⟩
  have e : r * (1 - r) * ((1 - (v : ℂ)) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1 =
      r * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2 : ℝ) + r ^ 2 * (v * (1 - v) * H.x 1 : ℝ) := by push_cast; ring
  rw [e, add_re, re_mul_ofReal, re_mul_ofReal]
  have x0 := H.x_gt 0; have x1 := H.x_gt 1; have x2 := H.x_gt 2; have y0 := H.x_lt 0; have y1 := H.x_lt 1; have y2 := H.x_lt 2
  have h0 := hv.1; have h1 := sub_nonneg.mpr hv.2
  have c1 : 0 ≤ (1 - v) * H.x 0 + v * H.x 2 := by positivity
  have c1' : (1 - v) * H.x 0 + v * H.x 2 ≤ 8 := by nlinarith
  have c2 : 0 ≤ v * (1 - v) * H.x 1 := by positivity
  have c2' : v * (1 - v) * H.x 1 ≤ 2 := by nlinarith [sq_nonneg (v - 1 / 2), mul_nonneg h0 h1]
  have := mul_le_mul_of_nonneg_right p c1; have := mul_le_mul_of_nonneg_right q c2
  linarith

theorem good_v {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Good r v := by
  obtain ⟨a, _, l, u, p, _⟩ := ellipse_two hv
  have n0 : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  have n1 : ‖1 - (r : ℂ)‖ = 1 - r := by rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
  have h0 := hr.1; have h1 := sub_nonneg.mpr hr.2
  refine ⟨by rw [norm_mul, norm_mul, n0, n1]; nlinarith [hr.2], by linarith, by rw [n0]; linarith [hr.2], fun H => ?_⟩
  have e : (r : ℂ) * (1 - r) * ((1 - v) * H.x 0 + v * H.x 2) + r ^ 2 * (v * (1 - v)) * H.x 1 =
      (r * (1 - r) * H.x 0 : ℝ) + v * (r * (1 - r) * (H.x 2 - H.x 0) : ℝ) + v * (1 - v) * (r ^ 2 * H.x 1 : ℝ) := by push_cast; ring
  rw [e, add_re, add_re, ofReal_re, re_mul_ofReal, re_mul_ofReal]
  have x0 := H.x_gt 0; have x1 := H.x_gt 1; have x2 := H.x_gt 2; have y0 := H.x_lt 0; have y1 := H.x_lt 1; have y2 := H.x_lt 2
  have c : 0 ≤ H.x 0 + v.re * (H.x 2 - H.x 0) := by
    rcases le_total (H.x 0) (H.x 2) with h | h <;> nlinarith
  have := mul_nonneg (mul_nonneg h0 h1) c
  have := mul_le_mul_of_nonneg_right p (show 0 ≤ r ^ 2 * H.x 1 by positivity)
  have : r ^ 2 * H.x 1 ≤ 8 := by nlinarith [hr.2]
  linarith

/-- **The slice of the triangle in `r`.** -/
def triangle_slice_r {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Slice (fun r => Program.q H.len none (r, v)) 2 500000 :=
  sliceOf (fun r => H.triExt r v) (fun _ hr => H.triExt_real ⟨hr, hv⟩) (fun _ hr => H.triExt_analytic analyticAt_id analyticAt_const (good_r hr hv))
    fun _ hr => H.triExt_le (good_r hr hv)

/-- **The slice of the triangle in `v`.** -/
def triangle_slice_v {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Slice (fun v => Program.q H.len none (r, v)) 2 500000 :=
  sliceOf (fun v => H.triExt r v) (fun _ hv => H.triExt_real ⟨hr, hv⟩) (fun _ hv => H.triExt_analytic analyticAt_const analyticAt_id (good_v hv hr))
    fun _ hv => H.triExt_le (good_v hv hr)
end HalfLengths

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.cols_q
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.Cols.Bounds.q_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.triExt_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.triExt_analytic
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.triangle_slice_r
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths.triangle_slice_v
