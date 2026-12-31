/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeBounds
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.ReferenceBalls
import Batteries.Tactic.OpenPrivate

/-! Reference-frame jets and cuff corrections for the trial node
evaluation. The rotation and the cubic extension use
the definitions in `TrialRows`. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Ba (i_in one_in add_in sub_in mul_in)
open Jb (stepJ dvJ scJ smJ subJ addJ acJ mulJ)
open LengthMap (rot)
open LengthMap.Program (ref)
open TrialSlices.Seam (seam_eq)
open private P Q T rotate seamFactor extension polynomialJet cuffData φ evenMode oddMode
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- Enclose the nine polynomials before the correction at the cuff. -/
def nine (G : GC) (x y : Jb) (c : List Jb → Bool) : Bool :=
  fJ (x.dv 2) fun a => fJ (y.dv 2) fun b => fJ (x.sm G.h) fun hx => fJ (y.sm G.h) fun hy =>
  fJ (hy.sub a) fun x1 => fJ ((hx.add b).sc (-1)) fun y1 => fJ ((a.add hy).sc (-1)) fun x2 => fJ (hx.sub b) fun y2 =>
  fJ (x.sm G.w) fun wx => fJ (y.sm G.y) fun yy => fJ (((wx.add yy).ac G.s).mul ((yy.sub wx).ac G.s)) fun l => fJ (l.mul ((yy.sc (-2)).ac G.s)) fun S =>
  pqt x y fun P0 Q0 T0 => pqt x1 y1 fun P1 Q1 T1 => pqt x2 y2 fun P2 Q2 T2 =>
  fJ (S.mul T0) fun U0 => fJ (S.mul T1) fun U1 => fJ (S.mul T2) fun U2 => c [P0, P1, P2, Q0, Q1, Q2, U0, U1, U2]


noncomputable def fns : List (Pl → ℝ) := [P ∘ rotate 0, P ∘ rotate 1, P ∘ rotate 2, Q ∘ rotate 0, Q ∘ rotate 1, Q ∘ rotate 2,
  fun p => seamFactor p * T (rotate 0 p), fun p => seamFactor p * T (rotate 1 p), fun p => seamFactor p * T (rotate 2 p)]


section
variable {p A B : Pl}

theorem nine_ok {G : GC} (hG : G.Ok) {x y : Jb} (hx : x.Ok p A B fun q => q.1) (hy : y.Ok p A B fun q => q.2) {c : List Jb → Bool} (hc : nine G x y c = true) :
    ∃ l, List.Forall₂ (fun (j : Jb) U => j.Ok p A B U) l fns ∧ c l = true := by
  rw [nine] at hc
  obtain ⟨a, i1, hc⟩ := stepJ (dvJ (k := 2) (by norm_num) hx) hc
  obtain ⟨b, i2, hc⟩ := stepJ (dvJ (k := 2) (by norm_num) hy) hc
  obtain ⟨hx', i3, hc⟩ := stepJ (smJ hG.h hx) hc
  obtain ⟨hy', i4, hc⟩ := stepJ (smJ hG.h hy) hc
  obtain ⟨x1, j1, hc⟩ := stepJ ((subJ i4 i1).cg (V := fun q => (rotate 1 q).1) fun q => by simp only [rotate, rot]; push_cast; ring) hc
  obtain ⟨y1, j2, hc⟩ := stepJ ((scJ (-1) (addJ i3 i2)).cg (V := fun q => (rotate 1 q).2) fun q => by simp only [rotate, rot]; push_cast; ring) hc
  obtain ⟨x2, j3, hc⟩ := stepJ ((scJ (-1) (addJ i1 i4)).cg (V := fun q => (rotate 2 q).1) fun q => by simp only [rotate, rot]; push_cast; ring) hc
  obtain ⟨y2, j4, hc⟩ := stepJ ((subJ i3 i2).cg (V := fun q => (rotate 2 q).2) fun q => by simp only [rotate, rot]; push_cast; ring) hc
  obtain ⟨wx, i5, hc⟩ := stepJ (smJ hG.w hx) hc
  obtain ⟨yy, i6, hc⟩ := stepJ (smJ hG.y hy) hc
  obtain ⟨l, i7, hc⟩ := stepJ (mulJ (acJ hG.s (addJ i5 i6)) (acJ hG.s (subJ i6 i5))) hc
  obtain ⟨S, iS, hc⟩ := stepJ ((mulJ i7 (acJ hG.s (scJ (-2) i6))).cg (V := seamFactor) fun q => (seam_eq q).symm) hc
  obtain ⟨P0, Q0, T0, a0, b0, c0, hc⟩ := pqt_ok hx hy hc
  obtain ⟨P1, Q1, T1, a1, b1, c1, hc⟩ := pqt_ok j1 j2 hc
  obtain ⟨P2, Q2, T2, a2, b2, c2, hc⟩ := pqt_ok j3 j4 hc
  obtain ⟨U0, d0, hc⟩ := stepJ (mulJ iS c0) hc
  obtain ⟨U1, d1, hc⟩ := stepJ (mulJ iS c1) hc
  obtain ⟨U2, d2, hc⟩ := stepJ (mulJ iS c2) hc
  exact ⟨_, .cons a0 (.cons a1 (.cons a2 (.cons b0 (.cons b1 (.cons b2 (.cons d0 (.cons d1 (.cons d2 .nil)))))))), hc⟩
end


def dl (P : Bool) (a b : Ba) : B2 := bif P then (a, b) else (Ba.i 0, Ba.i 0)
/-- cuff values of the nine functions and their derivatives, on the cuff `i` -/
def trl (i : Fin 3) (co dco si dsi : Ba) : List B2 :=
  [dl (0 == i) o1 (Ba.i 0), dl (1 == i) o1 (Ba.i 0), dl (2 == i) o1 (Ba.i 0), dl (0 == i) co dco, dl (1 == i) co dco, dl (2 == i) co dco, dl (0 == i) si dsi, dl (1 == i) si dsi, dl (2 == i) si dsi]
noncomputable def cr (k i : Fin 3) (a b : ℝ) : Pl := (if k = i then a else 0, if k = i then b else 0)
noncomputable def trs (i : Fin 3) (r : ℝ) : List Pl :=
  let c := Real.cos (Real.pi * r); let s := Real.sin (Real.pi * r)
  [cr 0 i 1 0, cr 1 i 1 0, cr 2 i 1 0, cr 0 i c (-Real.pi * s), cr 1 i c (-Real.pi * s), cr 2 i c (-Real.pi * s), cr 0 i s (Real.pi * c), cr 1 i s (Real.pi * c), cr 2 i s (Real.pi * c)]
theorem dl_in {k i : Fin 3} {a b : Ba} {x y : ℝ} (ha : a.In x) (hb : b.In y) : I2 (dl (k == i) a b) (cr k i x y) := by
  have z := (i_in 0).cg (y := 0) (by push_cast; rfl)
  by_cases h : k = i
  · subst h; simp only [dl, beq_self_eq_true, Bool.cond_true, cr, ite_true]; exact ⟨ha, hb⟩
  · simp only [dl, beq_eq_false_iff_ne.2 h, Bool.cond_false, cr, ite_eq_right h]; exact ⟨z, z⟩
theorem trl_in (i : Fin 3) {co dco si dsi : Ba} {r : ℝ} (h1 : co.In (Real.cos (Real.pi * r))) (h2 : dco.In (-Real.pi * Real.sin (Real.pi * r))) (h3 : si.In (Real.sin (Real.pi * r))) (h4 : dsi.In (Real.pi * Real.cos (Real.pi * r))) :
    List.Forall₂ I2 (trl i co dco si dsi) (trs i r) := by
  have z := (i_in 0).cg (y := 0) (by push_cast; rfl)
  exact .cons (dl_in one_in z) (.cons (dl_in one_in z) (.cons (dl_in one_in z) (.cons (dl_in h1 h2) (.cons (dl_in h1 h2) (.cons (dl_in h1 h2) (.cons (dl_in h3 h4) (.cons (dl_in h3 h4) (.cons (dl_in h3 h4) .nil))))))))

/-- cuff value minus polynomial, on the cuff -/
def gaps : List B2 → List Jb → (List B2 → Bool) → Bool
  | t :: ts, j :: js, c => fV (vd t (j.f, j.x)) fun g => gaps ts js fun l => c (g :: l)
  | [], [], c => c []
  | _, _, _ => false
noncomputable def gapR (p A : Pl) (t : Pl) (U : Pl → ℝ) : Pl := (t.1 - U p, t.2 - fderiv ℝ U p A)
theorem gaps_ok {p A B : Pl} {ts : List B2} {T : List Pl} (h : List.Forall₂ I2 ts T) {js : List Jb} {Us : List (Pl → ℝ)} (h' : List.Forall₂ (fun (j : Jb) U => j.Ok p A B U) js Us) {c : List B2 → Bool} (hc : gaps ts js c = true) :
    ∃ l, List.Forall₂ I2 l (List.zipWith (gapR p A) T Us) ∧ c l = true := by
  induction h generalizing js Us c with
  | nil => cases h' with
    | nil => exact ⟨[], .nil, hc⟩
    | cons => simp [gaps] at hc
  | @cons t T0 ts Ts a _ ih => cases h' with
    | nil => simp [gaps] at hc
    | @cons j U js Us b bs =>
      rw [gaps] at hc
      have k : I2 (vd t (j.f, j.x)) (gapR p A T0 U) := by obtain ⟨k1, k2, -⟩ := b.ji; exact ⟨sub_in a.1 k1, sub_in a.2 k2⟩
      obtain ⟨g, hg, hc⟩ := stepV k hc
      obtain ⟨l, hl, hc⟩ := ih bs hc; exact ⟨_, .cons hg hl, hc⟩
/-- the extension from the cuff: `k = (1 - v)³`, `k' = 3 (1 - v)²` -/
def exts (k k' : Ba) : List B2 → List Jb → (List Jb → Bool) → Bool
  | g :: gs, j :: js, c => fJ ⟨j.f.add (k.mul g.1), j.x.add (k.mul g.2), j.y.sub (k'.mul g.1)⟩ fun e => exts k k' gs js fun l => c (e :: l)
  | [], [], c => c []
  | _, _, _ => false
noncomputable def extR (κ κ' : ℝ) (p A B : Pl) (g : Pl) (U : Pl → ℝ) : TrialRows.Jet := (U p + κ * g.1, (fderiv ℝ U p A + κ * g.2, fderiv ℝ U p B - κ' * g.1))
theorem exts_ok {k k' : Ba} {κ κ' : ℝ} (hk : k.In κ) (hk' : k'.In κ') {p A B : Pl} {gs : List B2} {Gs : List Pl} (h : List.Forall₂ I2 gs Gs) {js : List Jb} {Us : List (Pl → ℝ)} (h' : List.Forall₂ (fun (j : Jb) U => j.Ok p A B U) js Us)
    {c : List Jb → Bool} (hc : exts k k' gs js c = true) : ∃ l, List.Forall₂ JI l (List.zipWith (extR κ κ' p A B) Gs Us) ∧ c l = true := by
  induction h generalizing js Us c with
  | nil => cases h' with
    | nil => exact ⟨[], .nil, hc⟩
    | cons => simp [exts] at hc
  | @cons g G0 gs Gs a _ ih => cases h' with
    | nil => simp [exts] at hc
    | @cons j U js Us b bs =>
      simp only [exts, fJ, fB_eq] at hc
      obtain ⟨l, hl, hc⟩ := ih bs hc
      have e : JI ⟨j.f.add (k.mul g.1), j.x.add (k.mul g.2), j.y.sub (k'.mul g.1)⟩ (extR κ κ' p A B G0 U) := by
        obtain ⟨k1, k2, k3⟩ := b.ji; exact ⟨add_in k1 (mul_in hk a.1), add_in k2 (mul_in hk a.2), sub_in k3 (mul_in hk' a.1)⟩
      exact ⟨_, .cons e hl, hc⟩


theorem E9_none (x : Pl) : fns.map (fun U => ((U (LengthMap.Program.Z ref none x), fderiv ℝ U (LengthMap.Program.Z ref none x) (LengthMap.Program.X ref none x), fderiv ℝ U (LengthMap.Program.Z ref none x) (LengthMap.Program.Y ref none x)) : TrialRows.Jet)) = E9 none x := rfl

theorem Z_edge (i : Fin 3) (r : ℝ) : LengthMap.Program.Z ref (some i) (r, 0) = LengthMap.Program.C ref i r := by simp [LengthMap.Program.Z]
theorem X_edge (i : Fin 3) (r : ℝ) : LengthMap.Program.X ref (some i) (r, 0) = LengthMap.Program.tp ref i r • (LengthMap.Program.B ref i - LengthMap.Program.A ref i) := by simp [LengthMap.Program.X]
theorem ext_eq (U : Pl → ℝ) (tr td : Fin 3 → ℝ → ℝ) (i : Fin 3) (x : Pl) :
    extR ((1 - x.2) ^ 3) (3 * (1 - x.2) ^ 2) (LengthMap.Program.Z ref (some i) x) (LengthMap.Program.X ref (some i) x) (LengthMap.Program.Y ref (some i) x)
      (gapR (LengthMap.Program.C ref i x.1) (LengthMap.Program.tp ref i x.1 • (LengthMap.Program.B ref i - LengthMap.Program.A ref i)) (tr i x.1, td i x.1) U) U = extension U tr td (some i) x := by
  simp only [extR, gapR, extension, polynomialJet, Z_edge, X_edge]
theorem E9_some (i : Fin 3) (x : Pl) :
    List.zipWith (extR ((1 - x.2) ^ 3) (3 * (1 - x.2) ^ 2) (LengthMap.Program.Z ref (some i) x) (LengthMap.Program.X ref (some i) x) (LengthMap.Program.Y ref (some i) x))
      (List.zipWith (gapR (LengthMap.Program.C ref i x.1) (LengthMap.Program.tp ref i x.1 • (LengthMap.Program.B ref i - LengthMap.Program.A ref i))) (trs i x.1) fns) fns = E9 (some i) x := by
  have f (k : Fin 3) : cr k i 1 0 = (cuffData k (fun _ => 1) i x.1, 0) := by
    simp [cr, cuffData]
  simp only [trs, fns, List.zipWith_cons_cons, List.zipWith_nil_left, E9, List.cons.injEq, and_true, φ, evenMode, oddMode]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f 0]; exact ext_eq _ (cuffData 0 fun _ => 1) (fun _ _ => 0) i x
  · rw [f 1]; exact ext_eq _ (cuffData 1 fun _ => 1) (fun _ _ => 0) i x
  · rw [f 2]; exact ext_eq _ (cuffData 2 fun _ => 1) (fun _ _ => 0) i x
  · exact ext_eq _ (cuffData 0 fun r => Real.cos (Real.pi * r)) (cuffData 0 fun r => -Real.pi * Real.sin (Real.pi * r)) _ _
  · exact ext_eq _ (cuffData 1 fun r => Real.cos (Real.pi * r)) (cuffData 1 fun r => -Real.pi * Real.sin (Real.pi * r)) _ _
  · exact ext_eq _ (cuffData 2 fun r => Real.cos (Real.pi * r)) (cuffData 2 fun r => -Real.pi * Real.sin (Real.pi * r)) _ _
  · exact ext_eq _ (cuffData 0 fun r => Real.sin (Real.pi * r)) (cuffData 0 fun r => Real.pi * Real.cos (Real.pi * r)) _ _
  · exact ext_eq _ (cuffData 1 fun r => Real.sin (Real.pi * r)) (cuffData 1 fun r => Real.pi * Real.cos (Real.pi * r)) _ _
  · exact ext_eq _ (cuffData 2 fun r => Real.sin (Real.pi * r)) (cuffData 2 fun r => Real.pi * Real.cos (Real.pi * r)) _ _

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.nine_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.trl_in
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.gaps_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.exts_ok
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.E9_none
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.E9_some
