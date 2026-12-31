/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedBlock
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule
/-! Identify the packed trial node values with the physical cofactors and density.
The metric, nodes and weights are those of `TrialTaylor.Rule`. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Real KYBall.KYNativeZQuadrature SurfaceTheta.DoubleTrial.KleinDensity
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor (th rX rXl rYl rW jcR trVal tgVal Nw c4 tr4C tg4C trCv tgCv tYl tXl tZl tKj trN tgN allN)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model (Nf)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule (cof tf nC nodes)

/-- polynomials in the node, trapezoid `(r, v)` -/
def trW (v : ℝ) : Nw := ⟨[1 - v, v, v * (1 - v)], [1 - v, (1 - v) * v, (1 - v) * v ^ 2, v, v ^ 2, v ^ 3], [-1, -1, v], []⟩
/-- polynomials in the node, triangle `(r, v)` -/
def tgW (r v : ℝ) : Nw := ⟨[1, r * (1 - r) * (1 - v), r * (1 - r) * v, r ^ 2 * v * (1 - v)], [1 - v, v, -v * (1 - v), -(1 - v) ^ 2, 2 * (1 - v) * v, -v ^ 2],
  [1 / 2, -1 / 2, -(v - 1 / 2), -(1 - v), v, (1 - v) * r, -v * r], [1, -1, 2 * r, -r ^ 2]⟩

namespace HalfLengths
variable (H : HalfLengths)

theorem J_eq (s : Option (Fin 3)) (x : ℝ × ℝ) : H.J s x = cross (H.X s x) (H.Y s x) * (1 / √(d (H.Z s x)) * (1 / √(d (H.Z s x)))) * (1 / √(d (H.Z s x))) ∨ d (H.Z s x) ≤ 0 := by
  rcases le_or_gt (d (H.Z s x)) 0 with h | h
  · exact .inr h
  · left; have s0 := (sqrt_pos.mpr h).ne'; have q := sq_sqrt h.le
    rw [J]; generalize √(d (H.Z s x)) = w at *; rw [← q]; field_simp

theorem trC_eq (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ closedSq) : trCv (H.yy i) H.T (th (H.a i / 2)) (H.a i / 2) x.1 (H.a i * (x.1 - 1 / 2)) (trW x.2) = cof H (some i) x := by
  have a := H.trap_value i hx 0 0 1 1
  have b := H.trap_value i hx 0 (1 / 2) 0 1
  have c := H.trap_value i hx 1 0 0 1
  have hd := H.Z_d (some i) hx
  simp only [trVal, Reduced.trNode] at a b c
  rw [trCv, tr4C, c4, cof]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only [trW]
  · refine Eq.trans ?_ (a.trans ?_)
    · simp only [LengthTaylor.dot, rX]; ring
    · ring
  · refine Eq.trans ?_ (b.trans ?_)
    · simp only [LengthTaylor.dot, rX, rXl]; ring
    · ring
  · refine Eq.trans ?_ (c.trans ?_)
    · simp only [LengthTaylor.dot, rX, rYl]; ring
    · ring
  · rw [(H.J_eq (some i) x).resolve_right (not_le.2 hd), ← H.d_some i x, H.j_some i x, s_sq]
    have m0 := sqrt_pos.mpr (H.yT_pos i); have hm := sq_sqrt (H.yT_pos i).le
    have e : H.yy i * (H.T - H.yy i) * (1 / √(H.yy i * (H.T - H.yy i))) = √(H.yy i * (H.T - H.yy i)) := by
      rw [mul_one_div, div_eq_iff m0.ne', ← pow_two, hm]
    simp only [LengthTaylor.dot, jcR, e, cc_real]; ring

theorem tgC_eq {x : ℝ × ℝ} (hx : x ∈ closedSq) : tgCv H.T (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2) (tgW x.1 x.2) = cof H none x := by
  have a := H.tri_value hx 0 0 1 1
  have b := H.tri_value hx 0 (1 / 2) 0 1
  have c := H.tri_value hx 1 0 0 1
  have hd := H.Z_d none hx
  simp only [tgVal, Reduced.tgNode] at a b c
  rw [tgCv, tg4C, c4, cof]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only [tgW]
  · refine Eq.trans ?_ (a.trans ?_)
    · simp only [LengthTaylor.dot, LengthTaylor.tX, tZl]; ring
    · ring
  · refine Eq.trans ?_ (b.trans ?_)
    · simp only [LengthTaylor.dot, LengthTaylor.tX, tXl]; ring
    · ring
  · refine Eq.trans ?_ (c.trans ?_)
    · simp only [LengthTaylor.dot, LengthTaylor.tX, tYl]; ring
    · ring
  · have j : cross (H.X none x) (H.Y none x) = H.frame.k ^ 2 * (H.g 0 + H.g 1 + H.g 2) := H.cross_XY none x
    rw [(H.J_eq none x).resolve_right (not_le.2 hd), ← H.d_none x, j, tKj, ← H.gR_eq.1, ← H.gR_eq.2.1, ← H.gR_eq.2.2, k_sq_eq_k2R]; ring

end HalfLengths

namespace Reduced
open HalfLengths
variable {n : ℕ} (nd wg : Fin n → ℝ)

/-- Node values for the trapezoid rows of the packed evaluator. -/
def nT (k : Fin 3) : List (ℝ × List (Nw × Nf)) :=
  List.ofFn fun i => ((1 + nd i) / 2,
    List.ofFn fun j => (trW (pt nd i j).2, tf nd wg (some k) i j))

/-- Node values for the triangle rows of the packed evaluator. -/
def nG : List (List (Nw × Nf)) :=
  List.ofFn fun i => List.ofFn fun j => (tgW (pt nd i j).1 (pt nd i j).2, tf nd wg none i j)

/-- The packed evaluator reads the same nodes, weights and trial jets as the
physical quadrature rule, in trapezoid order followed by the triangle. -/
theorem trial_nodes_eq {nd : Fin n → ℝ} (wg : Fin n → ℝ) (H : HalfLengths)
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1) :
    allN H.len (nT nd wg) (nG nd wg) = nodes nd wg H := by
  have t (k : Fin 3) : trN H.T (H.len k) (nT nd wg k) = nC nd wg H (some k) := by
    rw [trN, nT, List.map_ofFn, nC]; congr 1; funext i
    rw [Function.comp_apply, List.map_ofFn]; congr 1; funext j
    change (trCv (LengthTaylor.ch4 (H.len k)) H.T (LengthTaylor.th4 (H.len k))
        (H.len k / 4) (pt nd i j).1 (H.len k * (2 * (pt nd i j).1 - 1) / 4)
        (trW (pt nd i j).2), tf nd wg (some k) i j) =
      (cof H (some k) (pt nd i j), tf nd wg (some k) i j)
    rw [ch4_eq,
      show LengthTaylor.th4 (H.len k) = LengthTaylor.th (H.a k / 2) by
        rw [LengthTaylor.th4, LengthTaylor.th, len, show 2 * H.a k / 4 = H.a k / 2 by ring],
      show H.len k / 4 = H.a k / 2 by rw [len]; ring,
      show H.len k * (2 * (pt nd i j).1 - 1) / 4 =
          H.a k * ((pt nd i j).1 - 1 / 2) by rw [len]; ring,
      H.trC_eq k (pt_mem hn i j)]
  have g : tgN H.T (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2) (nG nd wg) = nC nd wg H none := by
    rw [tgN, nG, List.map_ofFn, nC]; congr 1; funext i
    rw [Function.comp_apply, List.map_ofFn]; congr 1; funext j
    change (tgCv H.T (1 / √H.Δ) (H.x 0) (H.x 1) (H.x 2)
        (tgW (pt nd i j).1 (pt nd i j).2), tf nd wg none i j) =
      (cof H none (pt nd i j), tf nd wg none i j)
    rw [H.tgC_eq (pt_mem hn i j)]
  simp only [nodes, allN, ch4_eq, tY_eq, dY_eq, ← x_yy]
  rw [t, t, t, g]

end Reduced
end Bolza.PaperSkeleton.IntegratedChart.LengthMap
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced.trial_nodes_eq
