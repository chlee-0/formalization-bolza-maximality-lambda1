/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeJets
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nodes
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedModel
import Batteries.Tactic.OpenPrivate

/-! Compare the physical trial jets and quadrature weights with the fixed-point
node table. The basis order and node model are those of
`TrialTaylor.Rule`. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Ba (dv_in sc_in sub_in)
open TrialTaylor.Rule (bas nf)
open private φ evenMode oddMode from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- Jets of the three cuff functions, three cosine modes and three sine modes. -/
noncomputable def E9 (s : TrialRows.Piece) (x : Pl) : List TrialRows.Jet :=
  [φ 0 s x, φ 1 s x, φ 2 s x, evenMode 0 s x, evenMode 1 s x, evenMode 2 s x, oddMode 0 s x, oddMode 1 s x, oddMode 2 s x]

def mixE : List Jb → List Jb
  | [a, b, c, d, e, f, _, _, _] => [(b.sub c).dv 2, (((a.sc 2).sub b).sub c).dv 4, d, e, f]
  | _ => []
def mixO : List Jb → List Jb
  | [_, _, _, _, _, _, a, b, c] => [a.dv 4, b.dv 4, c.dv 4]
  | _ => []
theorem mixE_ok {l : List Jb} {s : TrialRows.Piece} {x : Pl} (h : List.Forall₂ JI l (E9 s x)) : List.Forall₂ (fun b k => JI b (TrialRows.basisJet s x (bas k))) (mixE l) ev5 := by
  simp only [E9, List.forall₂_cons_right_iff, List.forall₂_nil_right_iff] at h
  obtain ⟨a, _, ha, ⟨b, _, hb, ⟨c, _, hc, ⟨d, _, hd, ⟨e, _, he, ⟨f, _, hf, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have e0 : TrialRows.basisJet s x (bas 0) = (1 / 2 : ℝ) • (φ 1 s x - φ 2 s x) := rfl
  have e1 : TrialRows.basisJet s x (bas 1) = (1 / 4 : ℝ) • ((2 : ℝ) • φ 0 s x - φ 1 s x - φ 2 s x) := rfl
  refine .cons ?_ (.cons ?_ (.cons hd (.cons he (.cons hf .nil))))
  · rw [e0]
    refine ⟨(dv_in (sub_in hb.1 hc.1) (by norm_num)).cg ?_, (dv_in (sub_in hb.2.1 hc.2.1) (by norm_num)).cg ?_, (dv_in (sub_in hb.2.2 hc.2.2) (by norm_num)).cg ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> push_cast <;> ring
  · rw [e1]
    refine ⟨(dv_in (sub_in (sub_in (sc_in 2 ha.1) hb.1) hc.1) (by norm_num)).cg ?_, (dv_in (sub_in (sub_in (sc_in 2 ha.2.1) hb.2.1) hc.2.1) (by norm_num)).cg ?_, (dv_in (sub_in (sub_in (sc_in 2 ha.2.2) hb.2.2) hc.2.2) (by norm_num)).cg ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> push_cast <;> ring
theorem mixO_ok {l : List Jb} {s : TrialRows.Piece} {x : Pl} (h : List.Forall₂ JI l (E9 s x)) : List.Forall₂ (fun b k => JI b (TrialRows.basisJet s x (bas k))) (mixO l) od3 := by
  simp only [E9, List.forall₂_cons_right_iff, List.forall₂_nil_right_iff] at h
  obtain ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨a, _, ha, ⟨b, _, hb, ⟨c, _, hc, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have q {b : Jb} {j : TrialRows.Jet} (h : JI b j) : JI (b.dv 4) ((1 / 4 : ℝ) • j) := by
    refine ⟨(dv_in h.1 (by norm_num)).cg ?_, (dv_in h.2.1 (by norm_num)).cg ?_, (dv_in h.2.2 (by norm_num)).cg ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> push_cast <;> ring
  exact .cons (q ha) (.cons (q hb) (.cons (q hc) .nil))

/-- the integer `t` of scale `2^60` is at most four units away from the ball, and the ball is in `[-4, 4]` -/
def ck6 (b : Ba) (t : Int) : Bool := Nat.ble ((b.n - t * 1048576).natAbs + b.e) 4194304 && Nat.ble (b.n.natAbs + b.e) (4 * N80)
theorem ck6_ok {b : Ba} {x : ℝ} {t : ℤ} (h : b.In x) (hc : ck6 b t = true) : |2 ^ 60 * x - (t : ℝ)| ≤ 4 ∧ |x| ≤ 4 := by
  rw [ck6, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc; obtain ⟨h1, h2⟩ := hc; simp only [Ba.In] at h
  have h1 : (((b.n - t * 1048576).natAbs : ℕ) : ℝ) + b.e ≤ 4194304 := by exact_mod_cast h1
  have h2 : ((b.n.natAbs : ℕ) : ℝ) + b.e ≤ 4 * N80 := by exact_mod_cast h2
  rw [nabs] at h1 h2; rw [N80_eq] at h2; push_cast at h1
  constructor
  · have a := abs_add_le (2 ^ 80 * x - (b.n : ℝ)) ((b.n : ℝ) - t * 1048576)
    rw [show (2 ^ 80 * x - (b.n : ℝ)) + ((b.n : ℝ) - t * 1048576) = 2 ^ 20 * (2 ^ 60 * x - t) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20)] at a
    have : (2 : ℝ) ^ 20 * |2 ^ 60 * x - t| ≤ 2 ^ 20 * 4 := by norm_num at a h h1 ⊢; linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have a := abs_add_le (2 ^ 80 * x - (b.n : ℝ)) (b.n : ℝ); rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at a
    have : (2 : ℝ) ^ 80 * |x| ≤ 2 ^ 80 * 4 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
def ckT : List Jb → List T3 → Bool
  | j :: js, t :: ts => fJ j (fun j => ck6 j.f t.f && (ck6 j.x t.x && ck6 j.y t.y)) && ckT js ts
  | [], [] => true
  | _, _ => false
theorem ckT_ok {s : TrialRows.Piece} {p q : ℝ × ℝ} {l : List Jb} {ks : List ℕ} (h : List.Forall₂ (fun b k => JI b (TrialRows.basisJet s (p.1, q.1) (bas k))) l ks) {ts : List T3} (hc : ckT l ts = true) :
    List.Forall₂ (fun t k => T3.ok t ((nf s p q).f k) ((nf s p q).x k) ((nf s p q).y k)) ts ks := by
  induction h generalizing ts with
  | nil => cases ts with | nil => exact .nil | cons => simp [ckT] at hc
  | cons a _ ih => cases ts with
    | nil => simp [ckT] at hc
    | cons t ts =>
      simp only [ckT, fJ, fB_eq, Bool.and_eq_true] at hc; obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc
      obtain ⟨a1, b1⟩ := ck6_ok a.1 h1; obtain ⟨a2, b2⟩ := ck6_ok a.2.1 h2; obtain ⟨a3, b3⟩ := ck6_ok a.2.2 h3
      exact .cons ⟨a1, a2, a3, b1, b2, b3⟩ (ih h4)
/-- the weight: at most `2^21` units of scale `2^60` away from `t`, and in `[0, 1]` -/
def ckW (b : Ba) (t : Int) : Bool := Nat.ble ((b.n - t * 1048576).natAbs + b.e) 2199023255552 && (decide ((b.e : Int) ≤ b.n) && decide (b.n + b.e ≤ S80))
theorem ckW_ok {b : Ba} {x : ℝ} {t : ℤ} (h : b.In x) (hc : ckW b t = true) : |2 ^ 60 * x - (t : ℝ)| ≤ 2097152 ∧ 0 ≤ x ∧ x ≤ 1 := by
  simp only [ckW, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hc; obtain ⟨h0, h1, h2⟩ := hc
  have h0 : (((b.n - t * 1048576).natAbs : ℕ) : ℝ) + b.e ≤ 2199023255552 := by exact_mod_cast h0
  rw [nabs] at h0; push_cast at h0
  have h1 : (b.e : ℝ) ≤ b.n := by exact_mod_cast h1
  have h2 : (b.n : ℝ) + b.e ≤ 2 ^ 80 := by rw [← S80_eq]; exact_mod_cast h2
  have h := abs_le.1 h
  refine ⟨?_, ?_, ?_⟩
  · have a := abs_add_le (2 ^ 80 * x - (b.n : ℝ)) ((b.n : ℝ) - t * 1048576)
    rw [show (2 ^ 80 * x - (b.n : ℝ)) + ((b.n : ℝ) - t * 1048576) = 2 ^ 20 * (2 ^ 60 * x - t) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20)] at a
    have h := abs_le.2 h
    have : (2 : ℝ) ^ 20 * |2 ^ 60 * x - t| ≤ 2 ^ 20 * 2097152 := by norm_num at a h h0 ⊢; linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have : 0 ≤ 2 ^ 80 * x := by linarith [h.1]
    exact nonneg_of_mul_nonneg_right this (by positivity)
  · have : 2 ^ 80 * x ≤ 2 ^ 80 * 1 := by linarith [h.2]
    exact le_of_mul_le_mul_left this (by positivity)
/-- the functions, the weight and the polynomials of a node -/
def ckN (l : List Jb) (w : Ba) (d : Nt) (pw py px pz : List Ba) : Bool :=
  (ckT (mixE l) d.g && ckT (mixO l) d.o) && (fB w (fun w => ckW w d.W) && ((chks pw d.w && chks py d.y) && (chks px d.x && chks pz d.z)))
theorem ckN_ok {s : TrialRows.Piece} {p q : ℝ × ℝ} {l : List Jb} (h : List.Forall₂ JI l (E9 s (p.1, q.1))) {w : Ba} (hw : w.In (2 * LengthMap.Program.om s (p.1, q.1) * (p.2 * q.2))) {d : Nt} {pw py px pz : List Ba} {N : Nw}
    (h1 : List.Forall₂ Ba.In pw N.w) (h2 : List.Forall₂ Ba.In py N.y) (h3 : List.Forall₂ Ba.In px N.x) (h4 : List.Forall₂ Ba.In pz N.z) (hc : ckN l w d pw py px pz = true) : d.ok N (nf s p q) := by
  simp only [ckN, fB_eq, Bool.and_eq_true] at hc; obtain ⟨⟨a, b⟩, c, ⟨e1, e2⟩, e3, e4⟩ := hc
  obtain ⟨w1, w2, w3⟩ := ckW_ok hw c
  exact ⟨chks_ok h1 e1, chks_ok h2 e2, chks_ok h3 e3, chks_ok h4 e4, w1, w2, w3, ckT_ok (mixE_ok h) a, ckT_ok (mixO_ok h) b⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.mixE_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.mixO_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.ck6_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.ckW_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.ckN_ok
