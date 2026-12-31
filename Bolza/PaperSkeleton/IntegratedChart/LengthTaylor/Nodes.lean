/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Ball

/-! The integer tables of the block check enclose the real nodes: a kernel check with integer balls.
Input: balls for the nodes and the weights of the rule. `rowC` checks the 46 entries of one row `r` and a lower bound for the reference area term of the row. -/
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Ba (one_in i_in add_in sub_in mul_in dv_in sc_in invB_ok isqB_ok exp_ok th_ok step)

/-! ## Program -/

def o1 : Ba := Ba.i 1
/-- constants of the reference surface: `1/T, 1/(T-1), y, T-y, 1-1/T, a/2, th (a/2), √(y(T-y)), x, k²` -/
structure KC where
  (iT h y Z k g t0 m x k2 : Ba)
/-- `a/2` in units `2^-80` with error `1000` -/
def aN : Int := 923964425836326519887132
def consts (c : KC → Bool) : Bool :=
  (Ba.i 2).isq fun q2 => fB (q2.sc 2) fun s2 => fB ((Ba.i 2).add (s2.sc 2)) fun u => u.isq fun qu => fB ((o1.add s2).add (u.mul qu)) fun V =>
  Ba.exp ⟨aN - 1000, 0⟩ fun E1 => Ba.exp ⟨aN + 1000, 0⟩ fun E2 => fB (E1.mul E1) fun F1 => fB (E2.mul E2) fun F2 =>
  bif decide (F1.n + F1.e < V.n - V.e) && decide (V.n + V.e < F2.n - F2.e) then
  fB (o1.add (s2.dv 2)) fun y => fB ((Ba.i 4).add (s2.sc 2)) fun x => fB (x.dv 3) fun T => (T.sub o1).inv fun h => T.inv fun iT => fB (T.sub y) fun Z =>
  fB (o1.sub iT) fun k => Ba.th ⟨aN, 1000⟩ fun t0 => fB (y.mul Z) fun M => M.isq fun qm => fB (M.mul qm) fun m => fB (k.mul (k.mul h)) fun k2 =>
  c ⟨iT, h, y, Z, k, ⟨aN, 1000⟩, t0, m, x, k2⟩ else false

/-- the integer `t` of scale `2^40` is at most `E` units away from each point of the ball -/
def chk (E : Nat) (b : Ba) (t : Int) : Bool := Nat.ble ((b.n - t * 1099511627776).natAbs + b.e) (E * 1099511627776)
def chks : List Ba → List Int → Bool | [], [] => true | b :: l, t :: m => fB b (fun b => chk 3 b t) && chks l m | _, _ => false

/-- values of a trapezoid row that do not depend on `v` -/
structure RT where
  (r C0 w0 w1 w2 e hf b22 : Ba)
def rowT (K : KC) (r : Ba) (c : RT → Bool) : Bool :=
  fB ((r.sc 2).sub o1) fun o => (K.g.mul o).th fun t => fB (K.t0.mul t) fun p => fB (p.sub (o.mul K.k)) fun e => fB (o.sub p) fun f => fB (o1.sub (t.mul t)) fun q =>
  fB ((K.t0.mul K.g).mul q) fun C0 => fB ((K.h.mul (K.y.sub o1)).mul q) fun w0 => fB (K.iT.add ((r.mul (o1.sub r)).mul ((K.k2.mul K.y).sc 4))) fun w1 =>
  fB (e.mul e) fun e2 => fB ((K.h.mul K.Z).mul (K.iT.mul K.iT)) fun hz => fB ((K.h.mul K.y).mul e2) fun hy => fB (hz.add hy) fun w2 =>
  fB ((K.h.mul K.Z).mul (K.k.mul f)) fun hf => fB (w2.sub ((K.h.mul K.y).mul (hf.mul (K.k.mul f)))) fun b22 => c ⟨r, C0, w0, w1, w2, e, hf, b22⟩
def trNd (K : KC) (R : RT) (wr v wv : Ba) (d : Nd) (acc : Ba) (c : Ba → Bool) : Bool :=
  fB (o1.sub v) fun u => fB (wr.mul wv) fun w => fB (v.mul u) fun vu => fB ((u.mul R.C0).add (v.mul K.k)) fun cc =>
  fB ((u.mul R.w0).add ((v.mul R.w1).add (vu.mul R.w2))) fun W => W.inv fun iW => W.isq fun iq => fB ((iW.mul iW).mul w) fun q => fB (o1.sub (v.mul K.iT)) fun l =>
  fB (cc.mul (K.h.mul K.y)) fun t => fB (q.mul R.b22) fun A => fB ((q.mul t).mul (R.e.add (R.hf.mul l))) fun B => fB (((q.mul t).mul cc).mul (o1.sub ((K.h.mul K.Z).mul (l.mul l)))) fun C =>
  fB (A.mul u) fun Au => fB (A.mul v) fun Av => fB (Au.mul v) fun Auv => fB (Av.mul v) fun Avv =>
  bif chks [u, v, vu] d.w && chks [Au, Auv, Auv.mul v, Av, Avv, Avv.mul v, B.sc 4, B.sc 4, (B.mul v).sc (-4)] d.x && chk 3 (C.sc 4) d.g then
    fB (acc.add ((((K.h.mul K.m).mul K.iT).mul (cc.mul (iW.mul iq))).mul (w.sc 12))) c else false
/-- values of a triangle row -/
structure RG where
  (r rr r2 kx kg yy b a22 : Ba)
def rowG (K : KC) (r : Ba) (c : RG → Bool) : Bool :=
  fB (r.mul (o1.sub r)) fun rr => fB (r.mul r) fun r2 => fB (K.k2.mul K.x) fun kx => fB ((K.k2.mul (K.y.mul K.Z)).sc 4) fun kg => fB ((r.sc 3).sub (Ba.i 2)) fun yy =>
  fB (K.k2.mul ((K.x.dv 2).add (kg.mul yy))) fun b => fB (K.k2.mul (K.x.sub (kg.mul (yy.mul yy)))) fun a22 => c ⟨r, rr, r2, kx, kg, yy, b, a22⟩
def tgNd (K : KC) (R : RG) (wr v wv : Ba) (d : Nd) (acc : Ba) (c : Ba → Bool) : Bool :=
  fB (o1.sub v) fun u => fB ((wr.mul wv).mul R.r) fun w => fB (v.mul u) fun vu => fB (o1.sub (v.sc 2)) fun X =>
  fB (K.iT.add (R.kx.mul (R.rr.add (R.r2.mul vu)))) fun W => W.inv fun iW => W.isq fun iq => fB ((iW.mul iW).mul w) fun q =>
  fB (q.mul R.a22) fun A => fB ((q.mul X).mul R.b) fun B => fB (q.mul (K.k2.mul ((K.x.mul (o1.sub vu)).sub (R.kg.mul (X.mul X))))) fun C =>
  fB (A.mul u) fun Au => fB (A.mul v) fun Av => fB (B.mul u) fun Bu => fB (B.mul v) fun Bv => fB (C.mul R.r) fun Cr =>
  bif chks [o1, R.rr.mul u, R.rr.mul v, R.r2.mul vu] d.w &&
    chks [Au.sub B, Av.add B, (C.sub (Au.mul v)).sub (B.mul X), (Au.mul u).sc (-1), (Au.mul v).sc 2, (Av.mul v).sc (-1), Bu.sc 2, Bv.sc (-2), (Bu.mul R.r).sc (-2), (Bv.mul R.r).sc 2, C.sc (-1), Cr.sc 2, (Cr.mul R.r).sc (-1)] d.x && chk 3 (Ba.i 0) d.g then
    fB (acc.add (((K.k2.mul K.m).mul (iW.mul iq)).mul (w.sc 12))) c else false
def trC (K : KC) (R : RT) (wr : Ba) : List (Ba × Ba) → List Nd → Ba → (Ba → Bool) → Bool
  | [], [], a, c => c a
  | p :: ps, d :: ds, a, c => trNd K R wr p.1 p.2 d a fun a => trC K R wr ps ds a c
  | _, _, _, _ => false
def tgC (K : KC) (R : RG) (wr : Ba) : List (Ba × Ba) → List Nd → Ba → (Ba → Bool) → Bool
  | [], [], a, c => c a
  | p :: ps, d :: ds, a, c => tgNd K R wr p.1 p.2 d a fun a => tgC K R wr ps ds a c
  | _, _, _, _ => false
/-- all checks of one row; `lo` is a lower bound of its reference area term in units `2^-80`, `t` the node of the table -/
def rowC (ps : List (Ba × Ba)) (p : Ba × Ba) (t : Int) (tN gN : List Nd) (lo : Int) : Bool :=
  chk 1 p.1 t && consts fun K => rowT K p.1 fun R => trC K R p.2 ps tN (Ba.i 0) fun a => rowG K p.1 fun G => tgC K G p.2 ps gN a fun a => decide (lo ≤ a.n - a.e)

/-! ## Real values on the reference surface -/

open Bolza.PaperSkeleton.IntegratedChart.LengthMap Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity
open Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced (al be ee ff alg_z trNode tgNode)

noncomputable abbrev bT : ℝ := bolza.T
noncomputable abbrev bY : ℝ := bolza.yy 0
noncomputable abbrev bG : ℝ := bolza.a 0 / 2
noncomputable abbrev bX : ℝ := bolza.x 0

structure KC.Ok (K : KC) : Prop where
  iT : K.iT.In (1 / bT)
  h : K.h.In (1 / (bT - 1))
  y : K.y.In bY
  Z : K.Z.In (bT - bY)
  k : K.k.In (1 - 1 / bT)
  g : K.g.In bG
  t0 : K.t0.In (th bG)
  m : K.m.In (√(bY * (bT - bY)))
  x : K.x.In bX
  k2 : K.k2.In (k2R bT)

theorem bolza_exp : Real.exp bG * Real.exp bG = 1 + √2 + √(2 + 2 * √2) := by
  have s := Real.sqrt_nonneg 2
  rw [← Real.exp_add, show bG + bG = Real.arcosh (1 + √2) by change Real.arcosh (1 + √2) / 2 + Real.arcosh (1 + √2) / 2 = _; ring, Real.exp_arcosh (by linarith)]
  congr 2; have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linear_combination this
theorem bolza_x : bX = 4 + √2 * 2 := by
  have s := Real.sqrt_nonneg 2
  change 2 * (Real.cosh (Real.arcosh (1 + √2)) + 1) = _; rw [Real.cosh_arcosh (by linarith)]; ring
theorem bolza_y : bY = 1 + √2 / 2 := by have := bolza.x_yy 0; have e := bolza_x; simp only [bX, bY] at *; linarith
theorem bolza_T : bT = bX / 3 := by
  have p : 0 < bX := by have := bolza.x_gt 0; simp only [bX]; linarith
  change bX * bX * bX / (2 * bX * bX + 2 * bX * bX + 2 * bX * bX - bX ^ 2 - bX ^ 2 - bX ^ 2) = _
  rw [show 2 * bX * bX + 2 * bX * bX + 2 * bX * bX - bX ^ 2 - bX ^ 2 - bX ^ 2 = 3 * (bX * bX) by ring]; field_simp

theorem root (x : ℝ) (h : 0 < x) : x * (1 / √x) = √x := by have := Real.sqrt_pos.2 h; have q := Real.sq_sqrt h.le; field_simp; linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem consts_ok {c : KC → Bool} (hc : consts c = true) : ∃ K : KC, K.Ok ∧ c K = true := by
  rw [consts] at hc
  obtain ⟨-, q2, i1, hc⟩ := isqB_ok (i_in 2) hc
  obtain ⟨s2, i2, hc⟩ := step ((sc_in 2 i1).cg (y := √2) (by have := root 2 two_pos; push_cast; linarith)) hc
  obtain ⟨u, i3, hc⟩ := step (add_in (i_in 2) (sc_in 2 i2)) hc
  obtain ⟨u0, qu, i4, hc⟩ := isqB_ok i3 hc
  obtain ⟨V, i5, hc⟩ := step ((add_in (add_in one_in i2) (mul_in i3 i4)).cg (y := Real.exp bG * Real.exp bG) (by rw [root _ u0, bolza_exp]; push_cast; rfl)) hc
  have e0 (z : ℤ) : (⟨z, 0⟩ : Ba).In (z / 2 ^ 80) := by simp only [Ba.In]; rw [mul_div_cancel₀ _ (by positivity)]; simp
  obtain ⟨E1, i6, hc⟩ := exp_ok (e0 _) hc; obtain ⟨E2, i7, hc⟩ := exp_ok (e0 _) hc
  obtain ⟨F1, i8, hc⟩ := step (mul_in i6 i6) hc; obtain ⟨F2, i9, hc⟩ := step (mul_in i7 i7) hc
  cases l : decide (F1.n + F1.e < V.n - V.e) && decide (V.n + V.e < F2.n - F2.e) with
  | false => rw [l] at hc; simp at hc
  | true =>
    rw [l, Bool.cond_true] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at l
    have l1 := Ba.lt_of i8 i5 l.1; have l2 := Ba.lt_of i5 i9 l.2
    simp only [← Real.exp_add] at l1 l2
    have l1 := Real.exp_lt_exp.1 l1; have l2 := Real.exp_lt_exp.1 l2
    have ig : (⟨aN, 1000⟩ : Ba).In bG := by
      have p : (0 : ℝ) < 2 ^ 80 := by positivity
      have l1 : ((aN - 1000 : ℤ) : ℝ) / 2 ^ 80 < bG := by linarith
      have l2 : bG < ((aN + 1000 : ℤ) : ℝ) / 2 ^ 80 := by linarith
      rw [div_lt_iff₀ p] at l1; rw [lt_div_iff₀ p] at l2; push_cast at l1 l2; simp only [Ba.In]; rw [abs_le]; push_cast; constructor <;> linarith
    clear i6 i7 i8 i9 l1 l2
    obtain ⟨y, iy, hc⟩ := step ((add_in one_in (dv_in i2 (k := 2) (by norm_num))).cg (y := bY) (by rw [bolza_y]; push_cast; rfl)) hc
    obtain ⟨x, ix, hc⟩ := step ((add_in (i_in 4) (sc_in 2 i2)).cg (y := bX) (by rw [bolza_x]; push_cast; ring)) hc
    obtain ⟨T, iT', hc⟩ := step ((dv_in ix (k := 3) (by norm_num)).cg (y := bT) (by rw [bolza_T]; push_cast; rfl)) hc
    obtain ⟨-, h, ih, hc⟩ := invB_ok (sub_in iT' one_in) hc
    obtain ⟨-, iT, ii, hc⟩ := invB_ok iT' hc
    obtain ⟨Z, iZ, hc⟩ := step (sub_in iT' iy) hc
    obtain ⟨k, ik, hc⟩ := step (sub_in one_in ii) hc
    obtain ⟨t0, i0, hc⟩ := th_ok ig hc
    obtain ⟨M, iM, hc⟩ := step (mul_in iy iZ) hc
    obtain ⟨M0, qm, iq, hc⟩ := isqB_ok iM hc
    obtain ⟨m, im, hc⟩ := step ((mul_in iM iq).cg (root _ M0)) hc
    obtain ⟨k2, i2', hc⟩ := step (mul_in ik (mul_in ik ih)) hc
    refine ⟨⟨iT, h, y, Z, k, ⟨aN, 1000⟩, t0, m, x, k2⟩, ?_, hc⟩
    exact ⟨ii, ih, iy, iZ, ik, ig, i0, im, ix, i2'⟩

/-! ## Rows -/

theorem chk_ok {E : ℕ} {b : Ba} {x : ℝ} {t : ℤ} (h : b.In x) (hc : chk E b t = true) : |2 ^ 40 * x - (t : ℝ)| ≤ (E : ℝ) := by
  have hc : (b.n - t * 1099511627776).natAbs + b.e ≤ E * 1099511627776 := by simpa [chk] using hc
  have hc : (((b.n - t * 1099511627776).natAbs : ℕ) : ℝ) + b.e ≤ E * 1099511627776 := by exact_mod_cast hc
  rw [nabs] at hc; push_cast at hc
  have a := abs_add_le (2 ^ 80 * x - (b.n : ℝ)) ((b.n : ℝ) - t * 1099511627776); simp only [Ba.In] at h
  have e : (2 ^ 80 * x - (b.n : ℝ)) + ((b.n : ℝ) - t * 1099511627776) = 2 ^ 40 * (2 ^ 40 * x - t) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)] at a
  have : (2 : ℝ) ^ 40 * |2 ^ 40 * x - t| ≤ 2 ^ 40 * (E : ℝ) := by norm_num at a h ⊢; linarith
  exact le_of_mul_le_mul_left this (by positivity)
theorem chks_ok {l : List Ba} {x : List ℝ} (h : List.Forall₂ Ba.In l x) {t : List ℤ} (hc : chks l t = true) : Nr t x := by
  induction h generalizing t with
  | nil => cases t with | nil => exact .nil | cons => simp [chks] at hc
  | cons a _ ih => cases t with
    | nil => simp [chks] at hc
    | cons t m => simp only [chks, Bool.and_eq_true, fB_eq] at hc; exact .cons (by simpa using chk_ok a hc.1) (ih hc.2)

/-- the parameter of `th` in the row `r` -/
noncomputable def bu (r : ℝ) : ℝ := bolza.a 0 * (r - 1 / 2)
noncomputable def rb22 (r : ℝ) : ℝ := 1 / (bT - 1) * (bT - bY) * (1 / bT * (1 / bT)) + 1 / (bT - 1) * bY * (rE bT (th bG) r (bu r) * rE bT (th bG) r (bu r)) -
  1 / (bT - 1) * bY * (1 / (bT - 1) * (bT - bY) * ((1 - 1 / bT) * rF (th bG) r (bu r)) * ((1 - 1 / bT) * rF (th bG) r (bu r)))
structure RT.Ok (R : RT) (r : ℝ) : Prop where
  C0 : R.C0.In (rC0 (th bG) bG (bu r))
  w0 : R.w0.In (1 / (bT - 1) * (bY - 1) * (1 - th (bu r) * th (bu r)))
  w1 : R.w1.In (1 / bT + r * (1 - r) * (4 * ((1 - 1 / bT) * ((1 - 1 / bT) * (1 / (bT - 1))) * bY)))
  w2 : R.w2.In (1 / (bT - 1) * (bT - bY) * (1 / bT * (1 / bT)) + 1 / (bT - 1) * bY * (rE bT (th bG) r (bu r) * rE bT (th bG) r (bu r)))
  e : R.e.In (rE bT (th bG) r (bu r))
  hf : R.hf.In (1 / (bT - 1) * (bT - bY) * ((1 - 1 / bT) * rF (th bG) r (bu r)))
  b22 : R.b22.In (rb22 r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rowT_ok {K : KC} (hK : K.Ok) {p : Ba} {r : ℝ} (hp : p.In r) {c : RT → Bool} (hc : rowT K p c = true) : ∃ R : RT, R.Ok r ∧ c R = true := by
  rw [rowT] at hc
  obtain ⟨o, io, hc⟩ := step (sub_in (sc_in 2 hp) one_in) hc
  obtain ⟨t, it, hc⟩ := th_ok ((mul_in hK.g io).cg (y := bu r) (by rw [bu, bG]; push_cast; ring)) hc
  obtain ⟨q, iq, hc⟩ := step (mul_in hK.t0 it) hc
  obtain ⟨e, ie, hc⟩ := step ((sub_in iq (mul_in io hK.k)).cg (y := rE bT (th bG) r (bu r)) (by rw [rE]; push_cast; rfl)) hc
  obtain ⟨f, jf, hc⟩ := step ((sub_in io iq).cg (y := rF (th bG) r (bu r)) (by rw [rF]; push_cast; rfl)) hc
  obtain ⟨q', iq', hc⟩ := step (sub_in one_in (mul_in it it)) hc
  obtain ⟨C0, i1, hc⟩ := step (mul_in (mul_in hK.t0 hK.g) iq') hc
  obtain ⟨w0, i2, hc⟩ := step (mul_in (mul_in hK.h (sub_in hK.y one_in)) iq') hc
  obtain ⟨w1, i3, hc⟩ := step ((add_in hK.iT (mul_in (mul_in hp (sub_in one_in hp)) (sc_in 4 (mul_in hK.k2 hK.y)))).cg (y := 1 / bT + r * (1 - r) * (4 * ((1 - 1 / bT) * ((1 - 1 / bT) * (1 / (bT - 1))) * bY))) (by rw [k2R]; push_cast; rfl)) hc
  obtain ⟨e2, i4, hc⟩ := step (mul_in ie ie) hc
  obtain ⟨hz, i5, hc⟩ := step (mul_in (mul_in hK.h hK.Z) (mul_in hK.iT hK.iT)) hc
  obtain ⟨hy, i6, hc⟩ := step (mul_in (mul_in hK.h hK.y) i4) hc
  obtain ⟨w2, i7, hc⟩ := step (add_in i5 i6) hc
  obtain ⟨hf, i8, hc⟩ := step (mul_in (mul_in hK.h hK.Z) (mul_in hK.k jf)) hc
  obtain ⟨b, i9, hc⟩ := step (sub_in i7 (mul_in (mul_in hK.h hK.y) (mul_in i8 (mul_in hK.k jf)))) hc
  refine ⟨⟨p, C0, w0, w1, w2, e, hf, b⟩, ?_, hc⟩
  exact ⟨i1, i2, i3, i7, ie, i8, i9⟩

theorem hsq : (1 / bolza.τ) ^ 2 = 1 / (bT - 1) := bolza.s_sq
theorem msq : √(bY * (bT - bY)) ^ 2 = bY * (bT - bY) := Real.sq_sqrt (bolza.yT_pos 0).le

/-- the metric of the reference surface at a trapezoid point -/
theorem trap_ref {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    bolza.G (some 0) x (bolza.Y (some 0) x) (bolza.Y (some 0) x) = rb22 x.1 / d (bolza.Z (some 0) x) ^ 2 ∧
    bolza.G (some 0) x (bolza.X (some 0) x) (bolza.Y (some 0) x) = -(2 * (bolza.cc_real 0 x.1 x.2 * (1 / (bT - 1) * bY)) *
      (rE bT (th bG) x.1 (bu x.1) + 1 / (bT - 1) * (bT - bY) * ((1 - 1 / bT) * rF (th bG) x.1 (bu x.1)) * (1 - x.2 * (1 / bT)))) / d (bolza.Z (some 0) x) ^ 2 ∧
    bolza.G (some 0) x (bolza.X (some 0) x) (bolza.X (some 0) x) = 4 * (bolza.cc_real 0 x.1 x.2 * (1 / (bT - 1) * bY)) * bolza.cc_real 0 x.1 x.2 *
      (1 - 1 / (bT - 1) * (bT - bY) * ((1 - x.2 * (1 / bT)) * (1 - x.2 * (1 / bT)))) / d (bolza.Z (some 0) x) ^ 2 ∧
    bolza.J (some 0) x = 1 / (d (bolza.Z (some 0) x) * √(d (bolza.Z (some 0) x))) * (2 * (1 / (bT - 1) * √(bY * (bT - bY)) * (1 / bT)) * bolza.cc_real 0 x.1 x.2) := by
  have hd := bolza.Z_d (some 0) hx; have T0 := bolza.T_pos.ne'
  have G (u v : ℝ × ℝ) : bolza.G (some 0) x u v = (Bolza.PaperSkeleton.IntegratedChart.LengthMap.dot u v - cross (bolza.Z (some 0) x) u * cross (bolza.Z (some 0) x) v) / d (bolza.Z (some 0) x) ^ 2 := by
    rw [gram_cross hd, HalfLengths.G, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd.ne')]
  have hs := hsq; have hm := msq
  have aq := alg_z (v := x.2) (r := x.1) (t₀ := th bG) (θ := th (bu x.1)) T0
  have ab : (ee bT x.1 (th bG * th (bu x.1)) + ff bT x.1 (th bG * th (bu x.1))) ^ 2 * bT - 4 * ee bT x.1 (th bG * th (bu x.1)) * ff bT x.1 (th bG * th (bu x.1)) * bY =
      bY * rE bT (th bG) x.1 (bu x.1) ^ 2 + (bT - bY) * (1 / bT) ^ 2 := by simp only [ff, ee, rE]; have : bT ≠ 0 := T0; field_simp; ring
  have ad : ff bT x.1 (th bG * th (bu x.1)) - ee bT x.1 (th bG * th (bu x.1)) = -rE bT (th bG) x.1 (bu x.1) := by simp only [ff, ee, rE]; ring
  have aq : 2 * (al bT x.2 x.1 (th bG * th (bu x.1)) * ff bT x.1 (th bG * th (bu x.1)) - be bT x.2 x.1 (th bG * th (bu x.1)) * ee bT x.1 (th bG * th (bu x.1))) =
      (1 - 1 / bT) * rF (th bG) x.1 (bu x.1) := aq
  have zx := bolza.zx_some 0 x; have zy := bolza.zy_some 0 x; have j := bolza.j_some 0 x; have hX := bolza.X_some 0 x; have hY := bolza.Y_some 0 x
  change _ = 1 / bolza.τ * bolza.cc_real 0 x.1 x.2 * (1 / bolza.τ * (1 - x.2 * (1 / bT))) * (2 * √(bY * (bT - bY))) at zx
  change _ = (1 / bolza.τ) ^ 2 * (al bT x.2 x.1 (th bG * th (bu x.1)) * ff bT x.1 (th bG * th (bu x.1)) - be bT x.2 x.1 (th bG * th (bu x.1)) * ee bT x.1 (th bG * th (bu x.1))) * (2 * √(bY * (bT - bY))) at zy
  change _ = 2 * (1 / bolza.τ) ^ 2 * bolza.cc_real 0 x.1 x.2 * √(bY * (bT - bY)) / bT at j
  change _ = (1 / bolza.τ * ee bT x.1 (th bG * th (bu x.1))) • bolza.n 0 + (1 / bolza.τ * ff bT x.1 (th bG * th (bu x.1))) • bolza.n (0 + 1) at hY
  have dt (a b c e : ℝ) : Bolza.PaperSkeleton.IntegratedChart.LengthMap.dot (a • bolza.n 0 + b • bolza.n (0 + 1)) (c • bolza.n 0 + e • bolza.n (0 + 1)) = (a + b) * (c + e) * bT - (a * e + b * c) * (2 * bY) := bolza.dot2 0 a b c e
  rw [G, G, G]
  generalize al bT x.2 x.1 (th bG * th (bu x.1)) * ff bT x.1 (th bG * th (bu x.1)) - be bT x.2 x.1 (th bG * th (bu x.1)) * ee bT x.1 (th bG * th (bu x.1)) = q at *
  generalize hee : ee bT x.1 (th bG * th (bu x.1)) = E at *; generalize hff : ff bT x.1 (th bG * th (bu x.1)) = F at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; rw [zy, hY, dt, rb22]
    generalize rE bT (th bG) x.1 (bu x.1) = e at *; generalize rF (th bG) x.1 (bu x.1) = f at *; generalize 1 / bolza.τ = s at *; generalize √(bY * (bT - bY)) = m at *; generalize 1 / (bT - 1) = h at *; generalize 1 / bT = u at *; generalize bT = T at *; generalize bY = y at *
    linear_combination s ^ 2 * ab + (y * e ^ 2 + (T - y) * u ^ 2 - (1 - u) ^ 2 * f ^ 2 * (y * (T - y)) * (s ^ 2 + h)) * hs - (1 - u) ^ 2 * f ^ 2 * s ^ 4 * hm - s ^ 4 * m ^ 2 * (2 * q + (1 - u) * f) * aq
  · congr 1; rw [zx, zy, hY, hX, dt]
    generalize rE bT (th bG) x.1 (bu x.1) = e at *; generalize rF (th bG) x.1 (bu x.1) = f at *; generalize 1 / bolza.τ = s at *; generalize √(bY * (bT - bY)) = m at *; generalize 1 / (bT - 1) = h at *; generalize 1 / bT = u at *; generalize bT = T at *; generalize bY = y at *; generalize bolza.cc_real 0 x.1 x.2 = c at *
    linear_combination 2 * s ^ 2 * c * y * ad - 2 * s ^ 4 * c * (1 - x.2 * u) * m ^ 2 * aq + (-2 * c * y * e - 2 * c * (1 - x.2 * u) * (1 - u) * f * (y * (T - y)) * (s ^ 2 + h)) * hs - 2 * c * (1 - x.2 * u) * (1 - u) * f * s ^ 4 * hm
  · congr 1; rw [zx, hX, dt]
    generalize 1 / bolza.τ = s at *; generalize √(bY * (bT - bY)) = m at *; generalize 1 / (bT - 1) = h at *; generalize 1 / bT = u at *; generalize bT = T at *; generalize bY = y at *; generalize bolza.cc_real 0 x.1 x.2 = c at *
    linear_combination (4 * c ^ 2 * y - 4 * c ^ 2 * (1 - x.2 * u) ^ 2 * (y * (T - y)) * (s ^ 2 + h)) * hs - 4 * c ^ 2 * (1 - x.2 * u) ^ 2 * s ^ 4 * hm
  · rw [HalfLengths.J, j, hs]; ring

/-- the metric of the reference surface at a triangle point -/
theorem tri_ref {x : ℝ × ℝ} (hx : x ∈ closedSq) :
    bolza.G none x (bolza.Y none x) (bolza.Y none x) = k2R bT * (bX - 4 * (k2R bT * (bY * (bT - bY))) * ((3 * x.1 - 2) * (3 * x.1 - 2))) / d (bolza.Z none x) ^ 2 ∧
    bolza.G none x (bolza.X none x) (bolza.Y none x) = -((1 - 2 * x.2) * (k2R bT * (bX / 2 + 4 * (k2R bT * (bY * (bT - bY))) * (3 * x.1 - 2)))) / d (bolza.Z none x) ^ 2 ∧
    bolza.G none x (bolza.X none x) (bolza.X none x) = k2R bT * (bX * (1 - x.2 * (1 - x.2)) - 4 * (k2R bT * (bY * (bT - bY))) * ((1 - 2 * x.2) * (1 - 2 * x.2))) / d (bolza.Z none x) ^ 2 ∧
    bolza.J none x = 1 / (d (bolza.Z none x) * √(d (bolza.Z none x))) * (6 * (k2R bT * √(bY * (bT - bY)))) := by
  have hd := bolza.Z_d none hx
  have G (u v : ℝ × ℝ) : bolza.G none x u v = (Bolza.PaperSkeleton.IntegratedChart.LengthMap.dot u v - cross (bolza.Z none x) u * cross (bolza.Z none x) v) / d (bolza.Z none x) ^ 2 := by
    rw [gram_cross hd, HalfLengths.G, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd.ne')]
  have g1 : bolza.g 1 = bolza.g 0 := rfl; have g2 : bolza.g 2 = bolza.g 0 := rfl; have x1 : bolza.x 1 = bX := rfl; have x2 : bolza.x 2 = bX := rfl; have x0 : bolza.x 0 = bX := rfl
  have j : cross (bolza.X none x) (bolza.Y none x) = bolza.frame.k ^ 2 * (bolza.g 0 + bolza.g 1 + bolza.g 2) := bolza.cross_XY none x
  have hk : bolza.frame.k ^ 2 = k2R bT := bolza.k_sq_eq_k2R
  have hg : bolza.g 0 ^ 2 = 4 * (bY * (bT - bY)) := bolza.g_sq 0
  have zx : cross (bolza.Z none x) (bolza.X none x) = bolza.frame.k ^ 2 * ((1 - 2 * x.2) * bolza.g 0) := by
    rw [X_none, Z_none, c_sum, g1, g2]; simp only [Matrix.cons_val]; ring
  have zy : cross (bolza.Z none x) (bolza.Y none x) = bolza.frame.k ^ 2 * ((3 * x.1 - 2) * bolza.g 0) := by
    rw [Y_none, Z_none, c_sum, g1, g2]; simp only [Matrix.cons_val]; ring
  rw [G, G, G]; refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; rw [zy, Y_none, x_sum, x0, x1, x2, ← hk]; simp only [Matrix.cons_val]; linear_combination -bolza.frame.k ^ 4 * (3 * x.1 - 2) ^ 2 * hg
  · congr 1; rw [zx, zy, X_none, Y_none, x_sum, x0, x1, x2, ← hk]; simp only [Matrix.cons_val]; linear_combination -bolza.frame.k ^ 4 * (1 - 2 * x.2) * (3 * x.1 - 2) * hg
  · congr 1; rw [zx, X_none, x_sum, x0, x1, x2, ← hk]; simp only [Matrix.cons_val]; linear_combination -bolza.frame.k ^ 4 * (1 - 2 * x.2) ^ 2 * hg
  · rw [HalfLengths.J, j, g1, g2, show bolza.g 0 = 2 * √(bY * (bT - bY)) from bolza.g_eq 0, hk]; ring

/-! ## Nodes -/

/-- the entries of the two real tables, `p = (r, w_r)`, `q = (v, w_v)` -/
noncomputable def trE (p q : ℝ × ℝ) : Nv := trNode (bolza.G (some 0) (p.1, q.1) (bolza.Y (some 0) (p.1, q.1)) (bolza.Y (some 0) (p.1, q.1))) (bolza.G (some 0) (p.1, q.1) (bolza.X (some 0) (p.1, q.1)) (bolza.Y (some 0) (p.1, q.1)))
  (bolza.G (some 0) (p.1, q.1) (bolza.X (some 0) (p.1, q.1)) (bolza.X (some 0) (p.1, q.1))) p.1 q.1 (p.2 * q.2)
noncomputable def tgE (p q : ℝ × ℝ) : Nv := tgNode (bolza.G none (p.1, q.1) (bolza.Y none (p.1, q.1)) (bolza.Y none (p.1, q.1))) (bolza.G none (p.1, q.1) (bolza.X none (p.1, q.1)) (bolza.Y none (p.1, q.1)))
  (bolza.G none (p.1, q.1) (bolza.X none (p.1, q.1)) (bolza.X none (p.1, q.1))) p.1 q.1 (p.2 * q.2 * p.1)
noncomputable def trJ (p q : ℝ × ℝ) : ℝ := p.2 * q.2 * (2 * (3 * bolza.J (some 0) (p.1, q.1)))
noncomputable def tgJ (p q : ℝ × ℝ) : ℝ := p.2 * q.2 * (2 * (p.1 * bolza.J none (p.1, q.1)))
/-- a pair of balls for a node in `[0, 1]` and its weight -/
def In2 (b : Ba × Ba) (p : ℝ × ℝ) : Prop := b.1.In p.1 ∧ b.2.In p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1

theorem trNd_ok {K : KC} (hK : K.Ok) {R : RT} {p q : ℝ × ℝ} (hR : R.Ok p.1) {wr : Ba} (hwr : wr.In p.2) (r0 : 0 ≤ p.1 ∧ p.1 ≤ 1) {b : Ba × Ba} (hq : In2 b q) {acc : Ba} {a : ℝ} (ha : acc.In a) {n : Nd} {c : Ba → Bool}
    (hc : trNd K R wr b.1 b.2 n acc c = true) : Nd.ok n (trE p q) ∧ ∃ z, z.In (a + trJ p q) ∧ c z = true := by
  obtain ⟨hv, hw, v0, v1⟩ := hq
  have hx : ((p.1, q.1) : ℝ × ℝ) ∈ closedSq := ⟨r0, v0, v1⟩
  obtain ⟨e1, e2, e3, e4⟩ := trap_ref hx
  obtain ⟨u, iu, hc⟩ := step (sub_in one_in hv) hc
  obtain ⟨w, iw, hc⟩ := step (mul_in hwr hw) hc
  obtain ⟨vu, ivu, hc⟩ := step (mul_in hv iu) hc
  obtain ⟨cc, icc, hc⟩ := step ((add_in (mul_in iu hR.C0) (mul_in hv hK.k)).cg (y := bolza.cc_real 0 p.1 q.1) rfl) hc
  obtain ⟨W, iW, hc⟩ := step ((add_in (mul_in iu hR.w0) (add_in (mul_in hv hR.w1) (mul_in ivu hR.w2))).cg (y := d (bolza.Z (some 0) (p.1, q.1)))
    (by rw [d_some]; simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, rW]; change _ = _; simp only [bu]; ring)) hc
  obtain ⟨-, iW', jW, hc⟩ := invB_ok iW hc
  obtain ⟨-, iq, jq, hc⟩ := isqB_ok iW hc
  obtain ⟨q', iq', hc⟩ := step (mul_in (mul_in jW jW) iw) hc
  obtain ⟨l, il, hc⟩ := step (sub_in one_in (mul_in hv hK.iT)) hc
  obtain ⟨t, it, hc⟩ := step (mul_in icc (mul_in hK.h hK.y)) hc
  obtain ⟨A, iA, hc⟩ := step (mul_in iq' hR.b22) hc
  obtain ⟨B, iB, hc⟩ := step (mul_in (mul_in iq' it) (add_in hR.e (mul_in hR.hf il))) hc
  obtain ⟨C, iC, hc⟩ := step (mul_in (mul_in (mul_in iq' it) icc) (sub_in one_in (mul_in (mul_in hK.h hK.Z) (mul_in il il)))) hc
  obtain ⟨Au, iAu, hc⟩ := step (mul_in iA iu) hc
  obtain ⟨Av, iAv, hc⟩ := step (mul_in iA hv) hc
  obtain ⟨Auv, iAuv, hc⟩ := step (mul_in iAu hv) hc
  obtain ⟨Avv, iAvv, hc⟩ := step (mul_in iAv hv) hc
  cases g : (chks [u, b.1, vu] n.w && chks [Au, Auv, Auv.mul b.1, Av, Avv, Avv.mul b.1, B.sc 4, B.sc 4, (B.mul b.1).sc (-4)] n.x && chk 3 (C.sc 4) n.g) with
  | false => rw [g] at hc; simp at hc
  | true =>
    rw [g, Bool.cond_true, fB_eq] at hc; simp only [Bool.and_eq_true] at g; obtain ⟨⟨g1, g2⟩, g3⟩ := g
    refine ⟨⟨chks_ok ?_ g1, chks_ok ?_ g2, ?_⟩, _, (add_in ha (mul_in (mul_in (mul_in (mul_in hK.h hK.m) hK.iT) (mul_in icc (mul_in jW jq))) (sc_in 12 iw))).cg ?_, hc⟩
    · exact .cons iu (.cons hv (.cons ivu .nil))
    · simp only [trE, trNode, e1, e2]
      exact .cons (iAu.cg (by ring)) (.cons (iAuv.cg (by ring)) (.cons ((mul_in iAuv hv).cg (by ring)) (.cons (iAv.cg (by ring)) (.cons (iAvv.cg (by ring)) (.cons ((mul_in iAvv hv).cg (by ring))
        (.cons ((sc_in 4 iB).cg (by push_cast; ring)) (.cons ((sc_in 4 iB).cg (by push_cast; ring)) (.cons ((sc_in (-4) (mul_in iB hv)).cg (by push_cast; ring)) .nil))))))))
    · refine (chk_ok (E := 3) ((sc_in 4 iC).cg ?_) g3).trans (by norm_num); simp only [trE, trNode, e3]; push_cast; ring
    · rw [trJ, e4]; push_cast; ring

structure RG.Ok (R : RG) (ρ : ℝ) : Prop where
  r : R.r.In ρ
  rr : R.rr.In (ρ * (1 - ρ))
  r2 : R.r2.In (ρ * ρ)
  kx : R.kx.In (k2R bT * bX)
  kg : R.kg.In (4 * (k2R bT * (bY * (bT - bY))))
  b : R.b.In (k2R bT * (bX / 2 + 4 * (k2R bT * (bY * (bT - bY))) * (3 * ρ - 2)))
  a22 : R.a22.In (k2R bT * (bX - 4 * (k2R bT * (bY * (bT - bY))) * ((3 * ρ - 2) * (3 * ρ - 2))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rowG_ok {K : KC} (hK : K.Ok) {p : Ba} {r : ℝ} (hp : p.In r) {c : RG → Bool} (hc : rowG K p c = true) : ∃ R : RG, R.Ok r ∧ c R = true := by
  rw [rowG] at hc
  obtain ⟨rr, i1, hc⟩ := step (mul_in hp (sub_in one_in hp)) hc
  obtain ⟨r2, i2, hc⟩ := step (mul_in hp hp) hc
  obtain ⟨kx, i3, hc⟩ := step (mul_in hK.k2 hK.x) hc
  obtain ⟨kg, i4, hc⟩ := step ((sc_in 4 (mul_in hK.k2 (mul_in hK.y hK.Z))).cg (y := 4 * (k2R bT * (bY * (bT - bY)))) (by push_cast; rfl)) hc
  obtain ⟨yy, i5, hc⟩ := step ((sub_in (sc_in 3 hp) (i_in 2)).cg (y := 3 * r - 2) (by push_cast; rfl)) hc
  obtain ⟨b, i6, hc⟩ := step (mul_in hK.k2 (add_in (dv_in hK.x (k := 2) (by norm_num)) (mul_in i4 i5))) hc
  obtain ⟨a, i7, hc⟩ := step (mul_in hK.k2 (sub_in hK.x (mul_in i4 (mul_in i5 i5)))) hc
  refine ⟨⟨p, rr, r2, kx, kg, yy, b, a⟩, ?_, hc⟩
  exact ⟨hp, i1, i2, i3, i4, i6.cg (by push_cast; rfl), i7⟩

theorem tgNd_ok {K : KC} (hK : K.Ok) {R : RG} {p q : ℝ × ℝ} (hR : R.Ok p.1) {wr : Ba} (hwr : wr.In p.2) (r0 : 0 ≤ p.1 ∧ p.1 ≤ 1) {b : Ba × Ba} (hq : In2 b q) {acc : Ba} {a : ℝ} (ha : acc.In a) {n : Nd} {c : Ba → Bool}
    (hc : tgNd K R wr b.1 b.2 n acc c = true) : Nd.ok n (tgE p q) ∧ ∃ z, z.In (a + tgJ p q) ∧ c z = true := by
  obtain ⟨hv, hw, v0, v1⟩ := hq
  have hx : ((p.1, q.1) : ℝ × ℝ) ∈ closedSq := ⟨r0, v0, v1⟩
  obtain ⟨e1, e2, e3, e4⟩ := tri_ref hx
  obtain ⟨u, iu, hc⟩ := step (sub_in one_in hv) hc
  obtain ⟨w, iw, hc⟩ := step (mul_in (mul_in hwr hw) hR.r) hc
  obtain ⟨vu, ivu, hc⟩ := step (mul_in hv iu) hc
  obtain ⟨X, iX, hc⟩ := step ((sub_in one_in (sc_in 2 hv)).cg (y := 1 - 2 * q.1) (by push_cast; rfl)) hc
  obtain ⟨W, iW, hc⟩ := step ((add_in hK.iT (mul_in hR.kx (add_in hR.rr (mul_in hR.r2 ivu)))).cg (y := d (bolza.Z none (p.1, q.1)))
    (by rw [d_none]; simp only [Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.dot, tW]; change _ = 1 * (1 / bT) + (_ * (k2R bT * bX) + (_ * (k2R bT * bX) + (_ * (k2R bT * bX) + 0))); ring)) hc
  obtain ⟨-, iW', jW, hc⟩ := invB_ok iW hc
  obtain ⟨-, iq, jq, hc⟩ := isqB_ok iW hc
  obtain ⟨q', iq', hc⟩ := step (mul_in (mul_in jW jW) iw) hc
  obtain ⟨A, iA, hc⟩ := step (mul_in iq' hR.a22) hc
  obtain ⟨B, iB, hc⟩ := step (mul_in (mul_in iq' iX) hR.b) hc
  obtain ⟨C, iC, hc⟩ := step (mul_in iq' (mul_in hK.k2 (sub_in (mul_in hK.x (sub_in one_in ivu)) (mul_in hR.kg (mul_in iX iX))))) hc
  obtain ⟨Au, iAu, hc⟩ := step (mul_in iA iu) hc
  obtain ⟨Av, iAv, hc⟩ := step (mul_in iA hv) hc
  obtain ⟨Bu, iBu, hc⟩ := step (mul_in iB iu) hc
  obtain ⟨Bv, iBv, hc⟩ := step (mul_in iB hv) hc
  obtain ⟨Cr, iCr, hc⟩ := step (mul_in iC hR.r) hc
  cases g : (chks [o1, R.rr.mul u, R.rr.mul b.1, R.r2.mul vu] n.w && chks [Au.sub B, Av.add B, (C.sub (Au.mul b.1)).sub (B.mul X), (Au.mul u).sc (-1), (Au.mul b.1).sc 2, (Av.mul b.1).sc (-1), Bu.sc 2, Bv.sc (-2),
      (Bu.mul R.r).sc (-2), (Bv.mul R.r).sc 2, C.sc (-1), Cr.sc 2, (Cr.mul R.r).sc (-1)] n.x && chk 3 (Ba.i 0) n.g) with
  | false => rw [g] at hc; simp at hc
  | true =>
    rw [g, Bool.cond_true, fB_eq] at hc; simp only [Bool.and_eq_true] at g; obtain ⟨⟨g1, g2⟩, g3⟩ := g
    refine ⟨⟨chks_ok ?_ g1, chks_ok ?_ g2, ?_⟩, _, (add_in ha (mul_in (mul_in (mul_in hK.k2 hK.m) (mul_in jW jq)) (sc_in 12 iw))).cg ?_, hc⟩
    · exact .cons one_in (.cons (mul_in hR.rr iu) (.cons (mul_in hR.rr hv) (.cons ((mul_in hR.r2 ivu).cg (by ring)) .nil)))
    · simp only [tgE, tgNode, e1, e2, e3]
      exact .cons ((sub_in iAu iB).cg (by ring)) (.cons ((add_in iAv iB).cg (by ring)) (.cons ((sub_in (sub_in iC (mul_in iAu hv)) (mul_in iB iX)).cg (by ring)) (.cons ((sc_in (-1) (mul_in iAu iu)).cg (by push_cast; ring))
        (.cons ((sc_in 2 (mul_in iAu hv)).cg (by push_cast; ring)) (.cons ((sc_in (-1) (mul_in iAv hv)).cg (by push_cast; ring)) (.cons ((sc_in 2 iBu).cg (by push_cast; ring)) (.cons ((sc_in (-2) iBv).cg (by push_cast; ring))
        (.cons ((sc_in (-2) (mul_in iBu hR.r)).cg (by push_cast; ring)) (.cons ((sc_in 2 (mul_in iBv hR.r)).cg (by push_cast; ring)) (.cons ((sc_in (-1) iC).cg (by push_cast; ring)) (.cons ((sc_in 2 iCr).cg (by push_cast; ring))
        (.cons ((sc_in (-1) (mul_in iCr hR.r)).cg (by push_cast; ring)) .nil))))))))))))
    · refine (chk_ok (E := 3) ((i_in 0).cg ?_) g3).trans (by norm_num); simp [tgE, tgNode]
    · rw [tgJ, e4]; push_cast; ring

/-! ## One row and the tables -/

theorem trC_ok {K : KC} (hK : K.Ok) {R : RT} {p : ℝ × ℝ} (hR : R.Ok p.1) {wr : Ba} (hwr : wr.In p.2) (r0 : 0 ≤ p.1 ∧ p.1 ≤ 1) {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)} (h : List.Forall₂ In2 ps cs) {ds : List Nd} {acc : Ba} {a : ℝ}
    (ha : acc.In a) {c : Ba → Bool} (hc : trC K R wr ps ds acc c = true) : List.Forall₂ Nd.ok ds (cs.map (trE p)) ∧ ∃ z, z.In (a + (cs.map (trJ p)).sum) ∧ c z = true := by
  induction h generalizing ds acc a with
  | nil => cases ds with | nil => exact ⟨.nil, acc, by simpa using ha, hc⟩ | cons => simp [trC] at hc
  | cons hq _ ih => cases ds with
    | nil => simp [trC] at hc
    | cons n ds =>
      obtain ⟨h1, z, hz, hc⟩ := trNd_ok hK hR hwr r0 hq ha hc; obtain ⟨h2, y, hy, hc⟩ := ih hz hc
      exact ⟨.cons h1 h2, y, hy.cg (by rw [List.map_cons, List.sum_cons, add_assoc]), hc⟩
theorem tgC_ok {K : KC} (hK : K.Ok) {R : RG} {p : ℝ × ℝ} (hR : R.Ok p.1) {wr : Ba} (hwr : wr.In p.2) (r0 : 0 ≤ p.1 ∧ p.1 ≤ 1) {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)} (h : List.Forall₂ In2 ps cs) {ds : List Nd} {acc : Ba} {a : ℝ}
    (ha : acc.In a) {c : Ba → Bool} (hc : tgC K R wr ps ds acc c = true) : List.Forall₂ Nd.ok ds (cs.map (tgE p)) ∧ ∃ z, z.In (a + (cs.map (tgJ p)).sum) ∧ c z = true := by
  induction h generalizing ds acc a with
  | nil => cases ds with | nil => exact ⟨.nil, acc, by simpa using ha, hc⟩ | cons => simp [tgC] at hc
  | cons hq _ ih => cases ds with
    | nil => simp [tgC] at hc
    | cons n ds =>
      obtain ⟨h1, z, hz, hc⟩ := tgNd_ok hK hR hwr r0 hq ha hc; obtain ⟨h2, y, hy, hc⟩ := ih hz hc
      exact ⟨.cons h1 h2, y, hy.cg (by rw [List.map_cons, List.sum_cons, add_assoc]), hc⟩

theorem rowC_ok {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)} (h : List.Forall₂ In2 ps cs) {b : Ba × Ba} {p : ℝ × ℝ} (hp : In2 b p) {t lo : ℤ} {tN gN : List Nd} (hc : rowC ps b t tN gN lo = true) :
    |2 ^ 40 * p.1 - t| ≤ 1 ∧ List.Forall₂ Nd.ok tN (cs.map (trE p)) ∧ List.Forall₂ Nd.ok gN (cs.map (tgE p)) ∧ lo ≤ 2 ^ 80 * ((cs.map (trJ p)).sum + (cs.map (tgJ p)).sum) := by
  rw [rowC, Bool.and_eq_true] at hc; obtain ⟨h0, hc⟩ := hc
  obtain ⟨hr, hw, r0⟩ := hp
  obtain ⟨K, hK, hc⟩ := consts_ok hc; obtain ⟨R, hR, hc⟩ := rowT_ok hK hr hc
  obtain ⟨h1, z, hz, hc⟩ := trC_ok hK hR hw r0 h (i_in 0) hc
  obtain ⟨G, hG, hc⟩ := rowG_ok hK hr hc; obtain ⟨h2, y, hy, hc⟩ := tgC_ok hK hG hw r0 h hz hc
  refine ⟨by simpa using chk_ok hr h0, h1, h2, ?_⟩
  have hc : lo ≤ y.n - y.e := by simpa using hc
  have hc : (lo : ℝ) ≤ y.n - y.e := by exact_mod_cast hc
  have := (abs_le.1 hy).1; push_cast at this; rw [zero_add] at this; linarith

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.rowC_ok
