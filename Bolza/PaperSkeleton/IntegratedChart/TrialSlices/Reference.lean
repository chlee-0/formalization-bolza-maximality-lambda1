/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialRows
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Polynomial
import Batteries.Tactic.OpenPrivate

/-! Real traces of the complex reference-frame jets.
The real identities use TrialRows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Reference

open LengthMap Complex TrialRows Polynomial
open Polynomial.Pol (Fine fX fY fC)
open private P Q T polynomialJet from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- The three polynomials of the cuff trial construction. -/
def pP : Pol :=
  let yy := Pol.Y.mul Pol.Y
  let xx := Pol.X.mul Pol.X
  (((Pol.Y.sc (-4)).add (yy.sc 2)).add ((yy.mul (yy.add (xx.sc 3))).sc 3)).sc (1 / 4)

def pQ : Pol :=
  (Pol.X.mul (((Pol.Y.sc 6).add ((Pol.X.mul Pol.X).sc 8)).add (Pol.cst (-3)))).sc (1 / 4)

def pT : Pol :=
  let yy := Pol.Y.mul Pol.Y
  let xx := Pol.X.mul Pol.X
  ((((Pol.cst 1).add (Pol.Y.sc (-1))).add ((yy.sc 2).add (xx.sc (-1)))).add
    ((Pol.Y.mul (xx.add yy)).sc (-2))).sc (5 / 16)

theorem fP : pP.Fine P := by
  refine ((((fY.sc _).add ((fY.mul fY).sc _)).add
    (((fY.mul fY).mul ((fY.mul fY).add ((fX.mul fX).sc _))).sc _)).sc _).cg ?_
  intro q
  change _ = (-4 * q.2 + 2 * q.2 ^ 2 + 3 * q.2 ^ 2 * (q.2 ^ 2 + 3 * q.1 ^ 2)) / 4
  ring

theorem fQ : pQ.Fine Q := by
  refine ((fX.mul (((fY.sc _).add ((fX.mul fX).sc _)).add (fC _))).sc _).cg ?_
  intro q
  change _ = q.1 * (3 * (2 * q.2 - 1) + 8 * q.1 ^ 2) / 4
  ring

theorem fT : pT.Fine T := by
  refine (((((fC _).add (fY.sc _)).add (((fY.mul fY).sc _).add ((fX.mul fX).sc _))).add
    ((fY.mul ((fX.mul fX).add (fY.mul fY))).sc _)).sc _).cg ?_
  intro q
  change _ = 5 * (1 - q.2 + 2 * q.2 ^ 2 - q.1 ^ 2 - 2 * q.2 * (q.1 ^ 2 + q.2 ^ 2)) / 16
  ring

/-- The value and the two reference frame derivatives. -/
structure CJ where
  f : ℂ
  x : ℂ
  y : ℂ
namespace CJ
def of (j : Jet) : CJ := ⟨j.1, j.2.1, j.2.2⟩
def sub (a b : CJ) : CJ := ⟨a.f - b.f, a.x - b.x, a.y - b.y⟩
def sc (c : ℝ) (a : CJ) : CJ := ⟨c * a.f, c * a.x, c * a.y⟩
theorem of_sub (a b : Jet) : of (a - b) = (of a).sub (of b) := by simp [of, sub]
theorem of_sc (c : ℝ) (a : Jet) : of (c • a) = (of a).sc c := by simp [of, sc]
structure Le (a : CJ) (φ ξ η : ℝ) : Prop where
  f : ‖a.f‖ ≤ φ
  x : ‖a.x‖ ≤ ξ
  y : ‖a.y‖ ≤ η
structure An (a : ℂ → CJ) (w : ℂ) : Prop where
  f : AnalyticAt ℂ (fun t => (a t).f) w
  x : AnalyticAt ℂ (fun t => (a t).x) w
  y : AnalyticAt ℂ (fun t => (a t).y) w
structure Co (a : ℝ × ℝ → CJ) : Prop where
  f : Continuous fun t => (a t).f
  x : Continuous fun t => (a t).x
  y : Continuous fun t => (a t).y
variable {a b : CJ} {φ ξ η φ' ξ' η' : ℝ}
theorem Le.sub (h : a.Le φ ξ η) (h' : b.Le φ' ξ' η') : (a.sub b).Le (φ + φ') (ξ + ξ') (η + η') :=
  ⟨(norm_sub_le _ _).trans (add_le_add h.f h'.f), (norm_sub_le _ _).trans (add_le_add h.x h'.x), (norm_sub_le _ _).trans (add_le_add h.y h'.y)⟩
theorem Le.sc {c : ℝ} (hc : 0 ≤ c) (h : a.Le φ ξ η) : (a.sc c).Le (c * φ) (c * ξ) (c * η) := by
  have n {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ t) : ‖(c : ℂ) * z‖ ≤ c * t := by rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left hz hc
  exact ⟨n h.f, n h.x, n h.y⟩
theorem Le.mono (h : a.Le φ ξ η) (h1 : φ ≤ φ') (h2 : ξ ≤ ξ') (h3 : η ≤ η') : a.Le φ' ξ' η' := ⟨h.f.trans h1, h.x.trans h2, h.y.trans h3⟩
theorem An.sub {a b : ℂ → CJ} {w : ℂ} (h : An a w) (h' : An b w) : An (fun t => (a t).sub (b t)) w := ⟨h.f.sub h'.f, h.x.sub h'.x, h.y.sub h'.y⟩
theorem An.sc {a : ℂ → CJ} {w : ℂ} (c : ℝ) (h : An a w) : An (fun t => (a t).sc c) w := ⟨analyticAt_const.mul h.f, analyticAt_const.mul h.x, analyticAt_const.mul h.y⟩
theorem Co.sub {a b : ℝ × ℝ → CJ} (h : Co a) (h' : Co b) : Co fun t => (a t).sub (b t) := ⟨h.f.sub h'.f, h.x.sub h'.x, h.y.sub h'.y⟩
theorem Co.sc {a : ℝ × ℝ → CJ} (c : ℝ) (h : Co a) : Co fun t => (a t).sc c := ⟨continuous_const.mul h.f, continuous_const.mul h.x, continuous_const.mul h.y⟩
end CJ

/-- Use a triple to carry the three jet majorants. -/
def LeT (b : ℝ × ℝ × ℝ) (a : CJ) : Prop := a.Le b.1 b.2.1 b.2.2

/-- the jet of a polynomial at a set of columns -/
def jet (P : Pol) (A : Cols) : CJ := ⟨P.F A.z, dotC (P.G A.z) A.u, dotC (P.G A.z) A.v⟩
theorem jet_le {P : Pol} {A : Cols} {R a g δ : ℝ} (h : P.Le R a g) (δ0 : 0 ≤ δ) (hz : nsq A.z ≤ R ^ 2) (hu : nsq A.u ≤ δ ^ 2) (hv : nsq A.v ≤ δ ^ 2) : (jet P A).Le a (g * δ) (g * δ) :=
  ⟨h.F _ hz, dotC_bound h.g0 δ0 (h.G _ hz) hu, dotC_bound h.g0 δ0 (h.G _ hz) hv⟩
theorem jet_an {P : Pol} {U : ℝ × ℝ → ℝ} (h : P.Fine U) {A : ℂ → Cols} {w : ℂ} (hA : Cols.Analytic A w) : CJ.An (fun t => jet P (A t)) w :=
  ⟨(h.an hA.1).1, analytic_dotC (h.an hA.1).2 hA.2.1, analytic_dotC (h.an hA.1).2 hA.2.2⟩

/-- the rotation from the frame of `HalfLengths.bolza` to the coordinates of the program -/
theorem frame : ∃ e : ℝ × ℝ, e.1 ^ 2 + e.2 ^ 2 = 1 ∧ ∀ s x, Program.X Program.ref s x = rot e.1 e.2 (bolza.X s x) ∧ Program.Y Program.ref s x = rot e.1 e.2 (bolza.Y s x) ∧ Program.Z Program.ref s x = rot e.1 e.2 (bolza.Z s x) := by
  obtain ⟨α, β, h, e⟩ := bolza.charts; exact ⟨(α, β), h, e⟩
def fr : ℝ × ℝ := frame.choose
theorem fr_sq : fr.1 ^ 2 + fr.2 ^ 2 = 1 := frame.choose_spec.1
theorem fr_eq (s x) : Program.X Program.ref s x = rot fr.1 fr.2 (bolza.X s x) ∧ Program.Y Program.ref s x = rot fr.1 fr.2 (bolza.Y s x) ∧ Program.Z Program.ref s x = rot fr.1 fr.2 (bolza.Z s x) := frame.choose_spec.2 s x

theorem jet_real {P : Pol} {U : ℝ × ℝ → ℝ} (h : P.Fine U) (s : Piece) (x : ℝ × ℝ) : jet (P.rt fr.1 fr.2) (bolza.cols s x) = CJ.of (polynomialJet U s x) := by
  obtain ⟨L, d, a, b⟩ := h.re (Program.Z Program.ref s x)
  obtain ⟨e1, e2, e3⟩ := fr_eq s x
  have q (w : ℝ × ℝ) : dotC ((P.rt fr.1 fr.2).G (up (bolza.Z s x))) (up w) = (L (rot fr.1 fr.2 w) : ℂ) := by
    simp only [Pol.rt]; rw [rotC_dot, rotC_up, rotC_up, ← e3, b]
  have f : (P.rt fr.1 fr.2).F (up (bolza.Z s x)) = (U (Program.Z Program.ref s x) : ℂ) := by simp only [Pol.rt]; rw [rotC_up, ← e3, a]
  simp only [jet, HalfLengths.cols, CJ.of, polynomialJet]
  rw [f, q, q, ← e1, ← e2, d.fderiv]

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Reference
