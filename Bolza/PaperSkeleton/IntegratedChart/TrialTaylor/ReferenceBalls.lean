/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nodes
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Seam
import Mathlib.Tactic.Module

/-! Reference geometry enclosures for the physical trial rows.
Use the existing reference seam identities and
the interval operations of the length certificate. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Ba (one_in i_in add_in sub_in mul_in dv_in sc_in invB_ok isqB_ok step)
open Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Bolza.PaperSkeleton.IntegratedChart.LengthMap.Program (ref)
open Bolza.PaperSkeleton.IntegratedChart.TrialRows (Plane)
open Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Seam (wω ry rs w_sq w_pos y_eq R2_eq sg_eq nv n_eq)

/-- constants of the reference surface: `√3/2, w, y₀, σ, 1/(σ(1 + c)), σ/R², √2, a/2, 1/th (a/2)` -/
structure GC where
  (h w y s q m s2 g it : Ba)

structure GC.Ok (G : GC) : Prop where
  h : G.h.In (√3 / 2)
  w : G.w.In wω
  y : G.y.In ry
  s : G.s.In rs
  q : G.q.In (1 / (rs * (1 + Program.c ref 0)))
  m : G.m.In (rs / Program.R2 ref)
  s2 : G.s2.In (√2)
  g : G.g.In bG
  it : G.it.In (1 / th bG)

private theorem w_eq : wω = √(1 + √2 / 2) := by rw [← w_sq, Real.sqrt_mul_self w_pos.le]
private theorem c_eq (i : Fin 3) : Program.c ref i = 1 + √2 := by
  change Real.cosh (2 * Real.arcosh (1 + √2) / 2) = _
  rw [show 2 * Real.arcosh (1 + √2) / 2 = Real.arcosh (1 + √2) by ring, Real.cosh_arcosh (by linarith [Real.sqrt_nonneg 2])]

/-! ## Constants -/

private def geometryBalls (K : KC) (c : GC → Bool) : Bool :=
  (Ba.i 2).isq fun q2 => fB (q2.sc 2) fun s2 => (Ba.i 3).isq fun q3 => fB ((q3.sc 3).dv 2) fun h =>
  (o1.add (s2.dv 2)).isq fun qw => fB ((o1.add (s2.dv 2)).mul qw) fun w => fB (w.mul q3) fun y => ((o1.add (s2.sc 2)).dv 3).isq fun qs => fB (((o1.add (s2.sc 2)).dv 3).mul qs) fun s =>
  ((Ba.i 2).add s2).inv fun iv => fB (qs.mul iv) fun q => (((Ba.i 4).add (s2.sc 2)).dv 3).inv fun iR => fB (s.mul iR) fun m => K.t0.inv fun it => c ⟨h, w, y, s, q, m, s2, K.g, it⟩

def consG (c : GC → Bool) : Bool :=
  consts fun K => geometryBalls K c

set_option maxHeartbeats 2000000 in
private theorem geometryBalls_ok {K : KC} (hK : K.Ok) {c : GC → Bool}
    (hc : geometryBalls K c = true) : ∃ G : GC, G.Ok ∧ c G = true := by
  unfold geometryBalls at hc
  obtain ⟨-, q2, i1, hc⟩ := isqB_ok (i_in 2) hc
  obtain ⟨s2, i2, hc⟩ := step ((sc_in 2 i1).cg (y := √2) (by have := root 2 two_pos; push_cast; linarith)) hc
  obtain ⟨-, q3, i3, hc⟩ := isqB_ok (i_in 3) hc
  obtain ⟨h, i4, hc⟩ := step ((dv_in (sc_in 3 i3) (k := 2) (by norm_num)).cg (y := √3 / 2) (by have := root 3 three_pos; push_cast; linarith)) hc
  obtain ⟨p1, qw, i5, hc⟩ := isqB_ok (add_in one_in (dv_in i2 (k := 2) (by norm_num))) hc
  obtain ⟨w, i6, hc⟩ := step ((mul_in (add_in one_in (dv_in i2 (k := 2) (by norm_num))) i5).cg (y := wω) (by rw [root _ p1, w_eq]; push_cast; rfl)) hc
  obtain ⟨y, i7, hc⟩ := step ((mul_in i6 i3).cg (y := ry) (by rw [y_eq]; push_cast; rfl)) hc
  obtain ⟨p2, qs, i8, hc⟩ := isqB_ok (dv_in (add_in one_in (sc_in 2 i2)) (k := 3) (by norm_num)) hc
  have es : √((1 + ((2 : ℤ) : ℝ) * √2) / ((3 : ℕ) : ℝ)) = rs := by rw [sg_eq]; push_cast; rw [mul_comm (2 : ℝ)]
  obtain ⟨s, i9, hc⟩ := step ((mul_in (dv_in (add_in one_in (sc_in 2 i2)) (k := 3) (by norm_num)) i8).cg (y := rs) (by rw [root _ p2, es])) hc
  rw [es] at i8
  obtain ⟨-, iv, j1, hc⟩ := invB_ok (add_in (i_in 2) i2) hc
  obtain ⟨q, j2, hc⟩ := step ((mul_in i8 j1).cg (y := 1 / (rs * (1 + Program.c ref 0))) (by rw [c_eq, one_div_mul_one_div, show ((2 : ℤ) : ℝ) + √2 = 1 + (1 + √2) by push_cast; ring])) hc
  obtain ⟨-, iR, j3, hc⟩ := invB_ok (dv_in (add_in (i_in 4) (sc_in 2 i2)) (k := 3) (by norm_num)) hc
  obtain ⟨m, j4, hc⟩ := step ((mul_in i9 j3).cg (y := rs / Program.R2 ref) (by rw [R2_eq, mul_one_div]; push_cast; rw [mul_comm (2 : ℝ)])) hc
  obtain ⟨-, it, j5, hc⟩ := invB_ok hK.t0 hc
  exact ⟨⟨h, w, y, s, q, m, s2, K.g, it⟩, ⟨i4, i6, i7, i9, j2, j4, i2, hK.g, j5⟩, hc⟩

theorem consG_ok {c : GC → Bool} (hc : consG c = true) : ∃ G : GC, G.Ok ∧ c G = true := by
  obtain ⟨K, hK, hGeometry⟩ := consts_ok (c := fun K => geometryBalls K c) hc
  exact geometryBalls_ok hK hGeometry

/-! ## Vectors and the constants of a piece -/

abbrev B2 := Ba × Ba
def I2 (b : B2) (p : Plane) : Prop := b.1.In p.1 ∧ b.2.In p.2
def va (a b : B2) : B2 := (a.1.add b.1, a.2.add b.2)
def vd (a b : B2) : B2 := (a.1.sub b.1, a.2.sub b.2)
def vs (k : Ba) (a : B2) : B2 := (k.mul a.1, k.mul a.2)
def fV (b : B2) (c : B2 → Bool) : Bool := fB b.1 fun x => fB b.2 fun y => c (x, y)
section
variable {a b : B2} {p q : Plane}
theorem stepV (h : I2 a p) {c : B2 → Bool} (hc : fV a c = true) : ∃ b, I2 b p ∧ c b = true := ⟨a, h, by simpa only [fV, fB_eq] using hc⟩
theorem I2.cg (h : I2 a p) (e : p = q) : I2 a q := e ▸ h
theorem va_in (h : I2 a p) (h' : I2 b q) : I2 (va a b) (p + q) := ⟨add_in h.1 h'.1, add_in h.2 h'.2⟩
theorem vd_in (h : I2 a p) (h' : I2 b q) : I2 (vd a b) (p - q) := ⟨sub_in h.1 h'.1, sub_in h.2 h'.2⟩
theorem vs_in {k : Ba} {κ : ℝ} (hk : k.In κ) (h : I2 a p) : I2 (vs k a) (κ • p) := ⟨mul_in hk h.1, mul_in hk h.2⟩
end
def nb (G : GC) : Fin 3 → B2 | 0 => (G.w.sc (-1), G.y.sc (-1)) | 1 => (G.w, G.y.sc (-1)) | 2 => (Ba.i 0, G.y.sc 2)
theorem nb_in {G : GC} (hG : G.Ok) (i : Fin 3) : I2 (nb G i) (Program.n ref i) := by
  rw [n_eq]; have a := (sc_in (-1) hG.w).cg (y := -wω) (by push_cast; ring); have b := (sc_in (-1) hG.y).cg (y := -ry) (by push_cast; ring)
  fin_cases i
  · exact ⟨a, b⟩
  · exact ⟨hG.w, b⟩
  · exact ⟨(i_in 0).cg (by push_cast; rfl), (sc_in 2 hG.y).cg (by push_cast; rfl)⟩

/-- `A, B - A, M_i, M_(i+1) - M_i` -/
def pcs (G : GC) (i : Fin 3) (c : B2 → B2 → B2 → B2 → Bool) : Bool :=
  fV (vs G.q (va (nb G i) (va (vs G.s2 (nb G i)) (nb G (i + 1))))) fun A => fV (vs (G.q.mul G.s2) (vd (nb G (i + 1)) (nb G i))) fun D =>
  fV (vs G.m (nb G i)) fun M => fV (vs G.m (vd (nb G (i + 1)) (nb G i))) fun E => c A D M E
theorem pcs_ok {G : GC} (hG : G.Ok) (i : Fin 3) {c : B2 → B2 → B2 → B2 → Bool} (hc : pcs G i c = true) :
    ∃ A D M E, I2 A (Program.A ref i) ∧ I2 D (Program.B ref i - Program.A ref i) ∧ I2 M (Program.M ref i) ∧ I2 E (Program.M ref (i + 1) - Program.M ref i) ∧ c A D M E = true := by
  rw [pcs] at hc
  have a := nb_in hG i; have b := nb_in hG (i + 1); have c0 : Program.c ref i = Program.c ref 0 := rfl; have c1 := c_eq 0
  obtain ⟨A, h1, hc⟩ := stepV ((vs_in hG.q (va_in a (va_in (vs_in hG.s2 a) b))).cg (q := Program.A ref i) (by
    rw [Program.A, c0, show Program.sig ref = rs from rfl]; congr 1; rw [c1, add_smul, one_smul, add_assoc])) hc
  obtain ⟨D, h2, hc⟩ := stepV ((vs_in (mul_in hG.q hG.s2) (vd_in b a)).cg (q := Program.B ref i - Program.A ref i) (by
    rw [Program.A, Program.B, c0, show Program.sig ref = rs from rfl, ← smul_sub, mul_smul]; congr 1; rw [c1]; module)) hc
  obtain ⟨M, h3, hc⟩ := stepV (vs_in hG.m a) hc
  obtain ⟨E, h4, hc⟩ := stepV ((vs_in hG.m (vd_in b a)).cg (q := Program.M ref (i + 1) - Program.M ref i) (by rw [Program.M, Program.M, smul_sub]; rfl)) hc
  exact ⟨A, D, M, E, h1, h2, h3, h4, hc⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.consG_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.nb_in
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.pcs_ok
