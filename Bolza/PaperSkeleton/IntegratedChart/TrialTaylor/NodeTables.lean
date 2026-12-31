/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.ReferenceJets
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeIdentity
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

/-! Soundness of the trapezoid and triangle node tables.
The conclusion uses the node lists of the checked physical rule identity. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Ba (one_in i_in add_in sub_in mul_in dv_in sc_in th_ok step)
open LengthMap (trW tgW)
open LengthMap.Program (ref)
open TrialTaylor.Model (Nf)
open TrialTaylor.Rule (nf)

private theorem a_eq (i : Fin 3) : LengthMap.Program.a ref i = 2 * bG := by change 2 * Real.arcosh (1 + √2) / 2 = 2 * (Real.arcosh (1 + √2) / 2); ring
private theorem tanh_th (u : ℝ) : Real.tanh u = th u := by rw [Real.tanh_eq_sinh_div_cosh, th]; ring

/-- values of a trapezoid row that do not depend on `v`: `C`, `C'`, `M_(i+1) - M_i`, `Y`, cuff gaps -/
structure RW where
  (C R E Y : B2)
  g : List B2
private def cuffRow (G : GC) (i : Fin 3) (r : Ba) (A D M E : B2)
    (c : RW → Bool) : Bool :=
  fB ((r.sc 2).sub o1) fun o => (G.g.mul o).th fun t => fB ((o1.add (t.mul G.it)).dv 2) fun s => fB ((G.g.mul (o1.sub (t.mul t))).mul G.it) fun tp =>
  fV (va A (vs s D)) fun C => fV (vs tp D) fun R => fV (vd (va M (vs r E)) C) fun Y => ((piB.mul o).dv 2).cs fun si co =>
  nine G ⟨C.1, R.1, R.1⟩ ⟨C.2, R.2, R.2⟩ fun l => fB (co.sc (-1)) fun co => fB ((piB.mul si).sc (-1)) fun dco => fB (piB.mul co) fun dsi => gaps (trl i co dco si dsi) l fun g => c ⟨C, R, E, Y, g⟩

def rowW (G : GC) (i : Fin 3) (r : Ba) (c : RW → Bool) : Bool :=
  pcs G i fun A D M E => cuffRow G i r A D M E c

structure RW.Ok (R : RW) (i : Fin 3) (r : ℝ) : Prop where
  C : I2 R.C (LengthMap.Program.C ref i r)
  D : I2 R.R (LengthMap.Program.tp ref i r • (LengthMap.Program.B ref i - LengthMap.Program.A ref i))
  E : I2 R.E (LengthMap.Program.M ref (i + 1) - LengthMap.Program.M ref i)
  Y : I2 R.Y (LengthMap.Program.M ref i + r • (LengthMap.Program.M ref (i + 1) - LengthMap.Program.M ref i) - LengthMap.Program.C ref i r)
  g : List.Forall₂ I2 R.g (List.zipWith (gapR (LengthMap.Program.C ref i r) (LengthMap.Program.tp ref i r • (LengthMap.Program.B ref i - LengthMap.Program.A ref i))) (trs i r) fns)
theorem coord_ok {a b c a' b' c' : Ba} {p A B : Pl} (h : I2 (a, a') p) (h1 : I2 (b, b') A) (h2 : I2 (c, c') B) : (⟨a, b, c⟩ : Jb).Ok p A B (fun q => q.1) ∧ (⟨a', b', c'⟩ : Jb).Ok p A B fun q => q.2 :=
  ⟨⟨ContinuousLinearMap.fst ℝ ℝ ℝ, hasFDerivAt_fst, h.1, h1.1, h2.1⟩, ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, hasFDerivAt_snd, h.2, h1.2, h2.2⟩⟩
set_option maxHeartbeats 2000000 in
private theorem cuffRow_ok {G : GC} (hG : G.Ok) (i : Fin 3)
    {b : Ba} {r : ℝ} (hr : b.In r) {A D M E : B2}
    (h1 : I2 A (LengthMap.Program.A ref i))
    (h2 : I2 D (LengthMap.Program.B ref i - LengthMap.Program.A ref i))
    (h3 : I2 M (LengthMap.Program.M ref i))
    (h4 : I2 E (LengthMap.Program.M ref (i + 1) - LengthMap.Program.M ref i))
    {c : RW → Bool} (hc : cuffRow G i b A D M E c = true) :
    ∃ R : RW, R.Ok i r ∧ c R = true := by
  unfold cuffRow at hc
  obtain ⟨o, i1, hc⟩ := step (sub_in (sc_in 2 hr) one_in) hc
  obtain ⟨t, i2, hc⟩ := th_ok (mul_in hG.g i1) hc
  have et : LengthMap.Program.th ref i r = th (bG * (((2 : ℤ) : ℝ) * r - 1)) := by rw [LengthMap.Program.th, tanh_th, a_eq]; congr 1; push_cast; ring
  have e0 : Real.tanh (LengthMap.Program.a ref i / 2) = th bG := by rw [tanh_th, a_eq]; congr 1; ring
  rw [← et] at i2
  obtain ⟨s, i3, hc⟩ := step ((dv_in (add_in one_in (mul_in i2 hG.it)) (k := 2) (by norm_num)).cg (y := LengthMap.Program.t ref i r) (by rw [LengthMap.Program.t, e0]; push_cast; ring)) hc
  obtain ⟨tp, i4, hc⟩ := step ((mul_in (mul_in hG.g (sub_in one_in (mul_in i2 i2))) hG.it).cg (y := LengthMap.Program.tp ref i r) (by rw [LengthMap.Program.tp, e0, a_eq]; ring)) hc
  obtain ⟨C, i5, hc⟩ := stepV (va_in h1 (vs_in i3 h2)) hc
  obtain ⟨R, i6, hc⟩ := stepV (vs_in i4 h2) hc
  obtain ⟨Y, i7, hc⟩ := stepV (vd_in (va_in h3 (vs_in hr h4)) i5) hc
  obtain ⟨si, co, j1, j2, hc⟩ := cs_ok (dv_in (mul_in pi_in i1) (k := 2) (by norm_num)) hc
  have a1 : Real.pi * (((2 : ℤ) : ℝ) * r - 1) / ((2 : ℕ) : ℝ) = Real.pi * r - Real.pi / 2 := by push_cast; ring
  rw [a1, Real.cos_sub_pi_div_two] at j1; rw [a1, Real.sin_sub_pi_div_two] at j2
  obtain ⟨kx, ky⟩ := coord_ok i5 i6 i6
  obtain ⟨l, hl, hc⟩ := nine_ok hG kx ky hc
  obtain ⟨co', j3, hc⟩ := step ((sc_in (-1) j2).cg (y := Real.cos (Real.pi * r)) (by push_cast; ring)) hc
  obtain ⟨dco, j4, hc⟩ := step ((sc_in (-1) (mul_in pi_in j1)).cg (y := -Real.pi * Real.sin (Real.pi * r)) (by push_cast; ring)) hc
  obtain ⟨dsi, j5, hc⟩ := step (mul_in pi_in j3) hc
  obtain ⟨g, hg, hc⟩ := gaps_ok (trl_in i j3 j4 j1 j5) hl hc
  exact ⟨⟨C, R, E, Y, g⟩, ⟨i5, i6, h4, i7, hg⟩, hc⟩

theorem rowW_ok {G : GC} (hG : G.Ok) (i : Fin 3) {b : Ba} {r : ℝ}
    (hr : b.In r) {c : RW → Bool} (hc : rowW G i b c = true) :
    ∃ R : RW, R.Ok i r ∧ c R = true := by
  obtain ⟨A, D, M, E, hA, hD, hM, hE, hRow⟩ :=
    pcs_ok hG i (c := fun A D M E => cuffRow G i b A D M E c) hc
  exact cuffRow_ok hG i hr hA hD hM hE hRow

def trN1 (G : GC) (R : RW) (wr v wv : Ba) (d : Nt) : Bool :=
  fB (o1.sub v) fun u => fV (va R.C (vs v R.Y)) fun Z => fV (va (vs u R.R) (vs v R.E)) fun X => nine G ⟨Z.1, X.1, R.Y.1⟩ ⟨Z.2, X.2, R.Y.2⟩ fun l =>
  fB (u.mul u) fun u2 => fB (u2.mul u) fun u3 => exts u3 (u2.sc 3) R.g l fun e => fB (v.mul u) fun vu => fB (v.mul v) fun v2 =>
  ckN e ((wr.mul wv).sc 2) d [u, v, vu] [u, vu, vu.mul v, v, v2, v2.mul v] [Ba.i (-1), Ba.i (-1), v] []
theorem trN1_ok {G : GC} (hG : G.Ok) {R : RW} {i : Fin 3} {p q : ℝ × ℝ} (hR : R.Ok i p.1) {wr v wv : Ba} (hwr : wr.In p.2) (hv : v.In q.1) (hwv : wv.In q.2) {d : Nt} (hc : trN1 G R wr v wv d = true) : d.ok (trW q.1) (nf (some i) p q) := by
  rw [trN1] at hc
  obtain ⟨u, i1, hc⟩ := step (sub_in one_in hv) hc
  obtain ⟨Z, i2, hc⟩ := stepV ((va_in hR.C (vs_in hv hR.Y)).cg (q := LengthMap.Program.Z ref (some i) (p.1, q.1)) rfl) hc
  obtain ⟨X, i3, hc⟩ := stepV ((va_in (vs_in i1 hR.D) (vs_in hv hR.E)).cg (q := LengthMap.Program.X ref (some i) (p.1, q.1)) (by simp only [LengthMap.Program.X, mul_smul])) hc
  obtain ⟨kx, ky⟩ := coord_ok i2 i3 (hR.Y : I2 (R.Y.1, R.Y.2) (LengthMap.Program.Y ref (some i) (p.1, q.1)))
  obtain ⟨l, hl, hc⟩ := nine_ok hG kx ky hc
  obtain ⟨u2, i4, hc⟩ := step (mul_in i1 i1) hc
  obtain ⟨u3, i5, hc⟩ := step (mul_in i4 i1) hc
  obtain ⟨e, he, hc⟩ := exts_ok (κ := (1 - q.1) ^ 3) (κ' := 3 * (1 - q.1) ^ 2) (i5.cg (by ring)) ((sc_in 3 i4).cg (by push_cast; ring)) hR.g hl hc
  have he : List.Forall₂ JI e (E9 (some i) (p.1, q.1)) := by rw [← E9_some]; exact he
  obtain ⟨vu, i6, hc⟩ := step (mul_in hv i1) hc
  obtain ⟨v2, i7, hc⟩ := step (mul_in hv hv) hc
  have m1 := (i_in (-1)).cg (y := -1) (by push_cast; rfl)
  refine ckN_ok he ((sc_in 2 (mul_in hwr hwv)).cg (by simp only [LengthMap.Program.om]; push_cast; ring)) ?_ ?_ ?_ ?_ hc
  · exact .cons i1 (.cons hv (.cons i6 .nil))
  · exact .cons i1 (.cons (i6.cg (by ring)) (.cons ((mul_in i6 hv).cg (by ring)) (.cons hv (.cons (i7.cg (by ring)) (.cons ((mul_in i7 hv).cg (by ring)) .nil)))))
  · exact .cons m1 (.cons m1 (.cons hv .nil))
  · exact .nil

/-- the triangle: `M₀`, `M₁ - M₀`, `M₂ - M₁` -/
def tgN1 (G : GC) (M E F : B2) (r wr v wv : Ba) (d : Nt) : Bool :=
  fB (o1.sub v) fun u => fV (va E (vs v F)) fun X => fV (va M (vs r X)) fun Z => nine G ⟨Z.1, X.1, F.1⟩ ⟨Z.2, X.2, F.2⟩ fun l =>
  fB (r.mul (o1.sub r)) fun rr => fB (r.mul r) fun r2 => fB (v.mul u) fun vu => fB (u.mul r) fun ur => fB (v.mul r) fun vr =>
  ckN l ((r.mul (wr.mul wv)).sc 2) d [o1, rr.mul u, rr.mul v, r2.mul vu] [u, v, vu.sc (-1), (u.mul u).sc (-1), vu.sc 2, (v.mul v).sc (-1)]
    [o1.dv 2, (o1.dv 2).sc (-1), (v.sub (o1.dv 2)).sc (-1), u.sc (-1), v, ur, vr.sc (-1)] [o1, o1.sc (-1), r.sc 2, r2.sc (-1)]
theorem tgN1_ok {G : GC} (hG : G.Ok) {M E F : B2} (hM : I2 M (LengthMap.Program.M ref 0)) (hE : I2 E (LengthMap.Program.M ref 1 - LengthMap.Program.M ref 0)) (hF : I2 F (LengthMap.Program.M ref 2 - LengthMap.Program.M ref 1)) {p q : ℝ × ℝ} {r wr v wv : Ba} (hr : r.In p.1) (hwr : wr.In p.2)
    (hv : v.In q.1) (hwv : wv.In q.2) {d : Nt} (hc : tgN1 G M E F r wr v wv d = true) : d.ok (tgW p.1 q.1) (nf none p q) := by
  rw [tgN1] at hc
  obtain ⟨u, i1, hc⟩ := step (sub_in one_in hv) hc
  obtain ⟨X, i2, hc⟩ := stepV ((va_in hE (vs_in hv hF)).cg (q := LengthMap.Program.X ref none (p.1, q.1)) rfl) hc
  obtain ⟨Z, i3, hc⟩ := stepV ((va_in hM (vs_in hr i2)).cg (q := LengthMap.Program.Z ref none (p.1, q.1)) rfl) hc
  obtain ⟨kx, ky⟩ := coord_ok i3 i2 (hF : I2 (F.1, F.2) (LengthMap.Program.Y ref none (p.1, q.1)))
  obtain ⟨l, hl, hc⟩ := nine_ok hG kx ky hc
  have he : List.Forall₂ JI l (E9 none (p.1, q.1)) := by rw [← E9_none, List.forall₂_map_right_iff]; exact hl.imp fun j U h => h.ji
  obtain ⟨rr, j1, hc⟩ := step (mul_in hr (sub_in one_in hr)) hc
  obtain ⟨r2, j2, hc⟩ := step (mul_in hr hr) hc
  obtain ⟨vu, j3, hc⟩ := step (mul_in hv i1) hc
  obtain ⟨ur, j4, hc⟩ := step (mul_in i1 hr) hc
  obtain ⟨vr, j5, hc⟩ := step (mul_in hv hr) hc
  have h2 := dv_in one_in (k := 2) (by norm_num)
  refine ckN_ok he ((sc_in 2 (mul_in hr (mul_in hwr hwv))).cg (by simp only [LengthMap.Program.om]; push_cast; ring)) ?_ ?_ ?_ ?_ hc
  · exact .cons one_in (.cons (mul_in j1 i1) (.cons (mul_in j1 hv) (.cons ((mul_in j2 j3).cg (by ring)) .nil)))
  · exact .cons i1 (.cons hv (.cons ((sc_in (-1) j3).cg (by push_cast; ring)) (.cons ((sc_in (-1) (mul_in i1 i1)).cg (by push_cast; ring)) (.cons ((sc_in 2 j3).cg (by push_cast; ring)) (.cons ((sc_in (-1) (mul_in hv hv)).cg (by push_cast; ring)) .nil)))))
  · exact .cons (h2.cg (by push_cast; rfl)) (.cons ((sc_in (-1) h2).cg (by push_cast; ring)) (.cons ((sc_in (-1) (sub_in hv h2)).cg (by push_cast; ring)) (.cons ((sc_in (-1) i1).cg (by push_cast; ring)) (.cons hv (.cons j4 (.cons ((sc_in (-1) j5).cg (by push_cast; ring)) .nil))))))
  · exact .cons one_in (.cons ((sc_in (-1) one_in).cg (by push_cast; ring)) (.cons ((sc_in 2 hr).cg (by push_cast; ring)) (.cons ((sc_in (-1) j2).cg (by push_cast; ring)) .nil)))

def allL (f : Ba → Ba → Nt → Bool) : List (Ba × Ba) → List Nt → Bool
  | p :: ps, d :: ds => f p.1 p.2 d && allL f ps ds
  | [], [] => true
  | _, _ => false
theorem allL_ok {f : Ba → Ba → Nt → Bool} {N : ℝ → Nw} {s : TrialRows.Piece} {p : ℝ × ℝ} (hf : ∀ {v wv : Ba} {q : ℝ × ℝ} {d : Nt}, v.In q.1 → wv.In q.2 → f v wv d = true → d.ok (N q.1) (nf s p q)) {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)}
    (h : List.Forall₂ In2 ps cs) {ds : List Nt} (hc : allL f ps ds = true) : List.Forall₂ (fun d (q : Nw × Nf) => Nt.ok d q.1 q.2) ds (cs.map fun q => (N q.1, nf s p q)) := by
  induction h generalizing ds with
  | nil => cases ds with | nil => exact .nil | cons => simp [allL] at hc
  | cons a _ ih => cases ds with
    | nil => simp [allL] at hc
    | cons d ds => rw [allL, Bool.and_eq_true] at hc; exact .cons (hf a.1 a.2.1 hc.1) (ih hc.2)

/-- one row of the table of the trapezoid `i` -/
def trTab (i : Fin 3) (ps : List (Ba × Ba)) (p : Ba × Ba) (t : Int) (ds : List Nt) : Bool := chk 1 p.1 t && consG fun G => rowW G i p.1 fun R => allL (trN1 G R p.2) ps ds
/-- one row of the table of the triangle -/
def tgTab (ps : List (Ba × Ba)) (p : Ba × Ba) (ds : List Nt) : Bool :=
  consG fun G => fV (vs G.m (nb G 0)) fun M => fV (vs G.m (vd (nb G 1) (nb G 0))) fun E => fV (vs G.m (vd (nb G 2) (nb G 1))) fun F => allL (tgN1 G M E F p.1 p.2) ps ds
theorem trTab_ok {i : Fin 3} {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)} (h : List.Forall₂ In2 ps cs) {b : Ba × Ba} {p : ℝ × ℝ} (hp : In2 b p) {t : ℤ} {ds : List Nt} (hc : trTab i ps b t ds = true) :
    |2 ^ 40 * p.1 - t| ≤ 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ List.Forall₂ (fun d (q : Nw × Nf) => Nt.ok d q.1 q.2) ds (cs.map fun q => (trW q.1, nf (some i) p q)) := by
  rw [trTab, Bool.and_eq_true] at hc; obtain ⟨h0, hc⟩ := hc
  obtain ⟨G, hG, hc⟩ := consG_ok hc; obtain ⟨R, hR, hc⟩ := rowW_ok hG i hp.1 hc
  exact ⟨by simpa using chk_ok hp.1 h0, hp.2.2.1, hp.2.2.2, allL_ok (N := trW) (fun a b => trN1_ok hG hR hp.2.1 a b) h hc⟩
theorem tgTab_ok {ps : List (Ba × Ba)} {cs : List (ℝ × ℝ)} (h : List.Forall₂ In2 ps cs) {b : Ba × Ba} {p : ℝ × ℝ} (hp : In2 b p) {ds : List Nt} (hc : tgTab ps b ds = true) :
    List.Forall₂ (fun d (q : Nw × Nf) => Nt.ok d q.1 q.2) ds (cs.map fun q => (tgW p.1 q.1, nf none p q)) := by
  obtain ⟨G, hG, hc⟩ := consG_ok hc
  have m (i j : Fin 3) := (vs_in hG.m (vd_in (nb_in hG i) (nb_in hG j))).cg (q := LengthMap.Program.M ref i - LengthMap.Program.M ref j) (by rw [LengthMap.Program.M, LengthMap.Program.M, smul_sub]; rfl)
  obtain ⟨M, h1, hc⟩ := stepV (vs_in hG.m (nb_in hG 0)) hc
  obtain ⟨E, h2, hc⟩ := stepV (m 1 0) hc
  obtain ⟨F, h3, hc⟩ := stepV (m 2 1) hc
  exact allL_ok (N := tgW p.1) (fun a b => tgN1_ok hG h1 h2 h3 hp.1 hp.2.1 a b) h hc

/-! ## The premises of the block theorem -/

section
variable {n : ℕ} (nd wg : Fin n → ℝ)
theorem nT_cols (k : Fin 3) : LengthMap.Reduced.nT nd wg k = (cols nd wg).map fun p => (p.1, (cols nd wg).map fun q => (trW q.1, nf (some k) p q)) := by
  rw [cols, List.map_ofFn, LengthMap.Reduced.nT]; congr 1; funext i; rw [Function.comp_apply, List.map_ofFn]; rfl
theorem nG_cols : LengthMap.Reduced.nG nd wg = (cols nd wg).map fun p => (cols nd wg).map fun q => (tgW p.1 q.1, nf none p q) := by
  rw [cols, List.map_ofFn, LengthMap.Reduced.nG]; congr 1; funext i; rw [Function.comp_apply, List.map_ofFn]; rfl
variable {nd wg}
theorem tabT_ok {k : Fin 3} {ps : List (Ba × Ba)} (hp : List.Forall₂ In2 ps (cols nd wg)) {tT : List (Int × List Nt)} (h : List.Forall₂ (fun p t => trTab k ps p t.1 t.2 = true) ps tT) : TabT tT (LengthMap.Reduced.nT nd wg k) := by
  rw [nT_cols, TabT]
  have key : ∀ (qs : List (Ba × Ba)) (cs : List (ℝ × ℝ)), List.Forall₂ In2 qs cs → ∀ T : List (Int × List Nt), List.Forall₂ (fun p t => trTab k ps p t.1 t.2 = true) qs T →
      TabT T (cs.map fun p => (p.1, (cols nd wg).map fun q => (trW q.1, nf (some k) p q))) := by
    intro qs cs hq; induction hq with
    | nil => intro T h; cases h; exact .nil
    | cons a _ ih => intro T h; cases h with | cons b bs => exact .cons (trTab_ok hp a b) (ih _ bs)
  exact key ps _ hp tT h
theorem tabG_ok {ps : List (Ba × Ba)} (hp : List.Forall₂ In2 ps (cols nd wg)) {gT : List (List Nt)} (h : List.Forall₂ (fun p t => tgTab ps p t = true) ps gT) : TabG gT (LengthMap.Reduced.nG nd wg) := by
  rw [nG_cols, TabG]
  have key : ∀ (qs : List (Ba × Ba)) (cs : List (ℝ × ℝ)), List.Forall₂ In2 qs cs → ∀ T : List (List Nt), List.Forall₂ (fun p t => tgTab ps p t = true) qs T →
      TabG T (cs.map fun p => (cols nd wg).map fun q => (tgW p.1 q.1, nf none p q)) := by
    intro qs cs hq; induction hq with
    | nil => intro T h; cases h; exact .nil
    | cons a _ ih => intro T h; cases h with | cons b bs => exact .cons (tgTab_ok hp a b) (ih _ bs)
  exact key ps _ hp gT h
end

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.rowW_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trN1_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tgN1_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tabT_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.tabG_ok
