/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.TrialPolynomials

/-! The holomorphic cuff correction for a value and two frame derivatives. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Extension

open LengthMap Polynomial Reference TrialPolynomials Complex
open TrialRows (Piece Jet)
open private φ evenMode oddMode extension cuffData polynomialJet
  from Bolza.PaperSkeleton.IntegratedChart.TrialRows

def tr (k : Fin 3) (r : ℂ) : ℂ := ![1, cos (Real.pi * r), sin (Real.pi * r)] k
def ts (k : Fin 3) (r : ℂ) : ℂ := ![0, -Real.pi * sin (Real.pi * r), Real.pi * cos (Real.pi * r)] k
def cu (i j : Fin 3) (t : ℂ) : ℂ := if i = j then t else 0

theorem tr_an {r : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (k i j : Fin 3) : AnalyticAt ℂ (fun t => cu i j (tr k (r t))) w ∧ AnalyticAt ℂ (fun t => cu i j (ts k (r t))) w := by
  have a : AnalyticAt ℂ (fun t => (Real.pi : ℂ) * r t) w := analyticAt_const.mul hr
  have c : AnalyticAt ℂ (fun t => cos ((Real.pi : ℂ) * r t)) w := analyticAt_cos.comp a
  have s : AnalyticAt ℂ (fun t => sin ((Real.pi : ℂ) * r t)) w := analyticAt_sin.comp a
  unfold cu; split_ifs
  · fin_cases k
    · exact ⟨analyticAt_const, analyticAt_const⟩
    · exact ⟨c, analyticAt_const.mul s⟩
    · exact ⟨s, analyticAt_const.mul c⟩
  · exact ⟨analyticAt_const, analyticAt_const⟩
theorem tr_co (k i j : Fin 3) : Continuous (fun r : ℂ => cu i j (tr k r)) ∧ Continuous fun r : ℂ => cu i j (ts k r) := by
  unfold cu; split_ifs
  · fin_cases k
    · exact ⟨continuous_const, continuous_const⟩
    · exact ⟨by change Continuous fun r : ℂ => cos (Real.pi * r); fun_prop, by change Continuous fun r : ℂ => -(Real.pi : ℂ) * sin (Real.pi * r); fun_prop⟩
    · exact ⟨by change Continuous fun r : ℂ => sin (Real.pi * r); fun_prop, by change Continuous fun r : ℂ => (Real.pi : ℂ) * cos (Real.pi * r); fun_prop⟩
  · exact ⟨continuous_const, continuous_const⟩

/-! ## The extension from the cuff -/

/-- `K = (1 - v)³`, `L = 3 (1 - v)²`, cuff value `τ` and slope `σ`, jet `a` at the point and `e` at the cuff -/
def ex (K L τ σ : ℂ) (a e : CJ) : CJ := ⟨a.f + K * (τ - e.f), a.x + K * (σ - e.x), a.y - L * (τ - e.f)⟩

def E (k i : Fin 3) : Piece → ℂ → ℂ → CJ
  | none, r, v => jet (q9 k i) (bolza.tri r v)
  | some j, r, v => ex ((1 - v) ^ 3) (3 * (1 - v) ^ 2) (cu i j (tr k r)) (cu i j (ts k r)) (jet (q9 k i) (bolza.trp j r v)) (jet (q9 k i) (bolza.trp j r 0))
def F9 (k i : Fin 3) : Piece → ℝ × ℝ → Jet := ![φ i, evenMode i, oddMode i] k
theorem E_real (k i : Fin 3) (s : Piece) (x : ℝ × ℝ) : E k i s x.1 x.2 = CJ.of (F9 k i s x) := by
  have key (U : ℝ × ℝ → ℝ) (P : Pol) (h : P.Fine U) (T T' : ℝ → ℝ) (t t' : ℂ) (e : t = T x.1) (e' : t' = T' x.1) (j : Fin 3) :
      ex ((1 - (x.2 : ℂ)) ^ 3) (3 * (1 - (x.2 : ℂ)) ^ 2) (cu i j t) (cu i j t') (jet (P.rt fr.1 fr.2) (bolza.trp j x.1 x.2)) (jet (P.rt fr.1 fr.2) (bolza.trp j x.1 0)) =
        CJ.of (extension U (cuffData i T) (cuffData i T') (some j) x) := by
    have r0 := HalfLengths.trp_real (H := bolza) j x.1 0; rw [ofReal_zero] at r0
    rw [HalfLengths.trp_real, r0, jet_real h, jet_real h]
    have c1 : cu i j t = ((cuffData i T j x.1 : ℝ) : ℂ) := by unfold cu cuffData; split_ifs <;> simp [e]
    have c2 : cu i j t' = ((cuffData i T' j x.1 : ℝ) : ℂ) := by unfold cu cuffData; split_ifs <;> simp [e']
    rw [c1, c2]; simp only [ex, CJ.of, extension]; push_cast; rfl
  rcases s with _ | j
  · have : E k i none x.1 x.2 = CJ.of (polynomialJet (U9 k i) none x) := by
      change jet (q9 k i) (bolza.tri x.1 x.2) = _; rw [HalfLengths.tri_real]; exact jet_real (f9 k i) none x
    rw [this]; fin_cases k <;> rfl
  · have z : (cuffData i fun _ => 0) = fun _ _ => (0 : ℝ) := by funext a b; simp [cuffData]
    fin_cases k
    · have := key _ _ (f9 0 i) (fun _ => 1) (fun _ => 0) 1 0 (by simp) (by simp) j; rw [z] at this; exact this
    · exact key _ _ (f9 1 i) (fun r => Real.cos (Real.pi * r)) (fun r => -Real.pi * Real.sin (Real.pi * r)) _ _ (by push_cast; rfl) (by push_cast; rfl) j
    · exact key _ _ (f9 2 i) (fun r => Real.sin (Real.pi * r)) (fun r => Real.pi * Real.cos (Real.pi * r)) _ _ (by push_cast; rfl) (by push_cast; rfl) j

theorem E_an_some (k i j : Fin 3) {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) (h0 : cosh (bolza.a j * (r w - 1 / 2)) ≠ 0) : CJ.An (fun t => E k i (some j) (r t) (v t)) w := by
  have one : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  have a := jet_an ((f9 k i).rt fr.1 fr.2) (bolza.trp_analytic j hr hv h0)
  have e := jet_an ((f9 k i).rt fr.1 fr.2) (bolza.trp_analytic j hr (analyticAt_const (v := (0 : ℂ))) h0)
  obtain ⟨t1, t2⟩ := tr_an hr k i j
  have K := (one.sub hv).pow 3; have L := (analyticAt_const (v := (3 : ℂ))).mul ((one.sub hv).pow 2)
  exact ⟨a.f.add (K.mul (t1.sub e.f)), a.x.add (K.mul (t2.sub e.x)), a.y.sub (L.mul (t1.sub e.f))⟩
theorem E_an_none (k i : Fin 3) {r v : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (hv : AnalyticAt ℂ v w) : CJ.An (fun t => E k i none (r t) (v t)) w :=
  jet_an ((f9 k i).rt fr.1 fr.2) (bolza.tri_analytic hr hv)

theorem up_co {X' : Type*} [TopologicalSpace X'] {f : X' → ℝ × ℝ} (h : Continuous f) : Continuous fun t => up (f t) := by unfold up; fun_prop
theorem jet_co {P : Pol} {U : ℝ × ℝ → ℝ} (h : P.Fine U) (s : Piece) {m : ℝ × ℝ → ℝ × ℝ} (hm : Continuous m) : CJ.Co fun x => jet P (bolza.cols s (m x)) := by
  have z := up_co ((bolza.Z_contDiff s).continuous.comp hm); have u := up_co ((bolza.X_continuous s).comp hm); have v := up_co ((bolza.Y_continuous s).comp hm)
  have dc {p q : ℝ × ℝ → C2} (hp : Continuous p) (hq : Continuous q) : Continuous fun t => dotC (p t) (q t) := by unfold dotC; fun_prop
  exact ⟨h.co.1.comp z, dc (h.co.2.comp z) u, dc (h.co.2.comp z) v⟩
theorem E_co (k i : Fin 3) (s : Piece) : CJ.Co fun x => E k i s x.1 x.2 := by
  have h := (f9 k i).rt fr.1 fr.2
  rcases s with _ | j
  · have e : (fun x : ℝ × ℝ => E k i none x.1 x.2) = fun x => jet ((p9 k i).rt fr.1 fr.2) (bolza.cols none (id x)) :=
      funext fun x => by change jet (q9 k i) (bolza.tri x.1 x.2) = _; rw [HalfLengths.tri_real]; rfl
    rw [e]; exact jet_co h none continuous_id
  · have a := jet_co h (some j) continuous_id
    have e := jet_co h (some j) (m := fun x => (x.1, 0)) (by fun_prop)
    have c : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) := by fun_prop
    have t1 := (tr_co k i j).1.comp c; have t2 := (tr_co k i j).2.comp c
    have K : Continuous fun x : ℝ × ℝ => (1 - (x.2 : ℂ)) ^ 3 := by fun_prop
    have L : Continuous fun x : ℝ × ℝ => 3 * (1 - (x.2 : ℂ)) ^ 2 := by fun_prop
    have r0 (x : ℝ × ℝ) := HalfLengths.trp_real (H := bolza) j x.1 0
    simp only [ofReal_zero] at r0
    refine ⟨(a.f.add (K.mul (t1.sub e.f))).congr fun x => ?_, (a.x.add (K.mul (t2.sub e.x))).congr fun x => ?_, (a.y.sub (L.mul (t1.sub e.f))).congr fun x => ?_⟩ <;>
      · simp only [E, ex, HalfLengths.trp_real, r0, q9]; rfl

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Extension
