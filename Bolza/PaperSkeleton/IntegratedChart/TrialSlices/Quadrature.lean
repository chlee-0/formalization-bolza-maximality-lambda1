/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Density
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices.EllipseBounds

/-! The two slices of a trial integrand on each of the four pieces.
`LengthMap.sliceOf` uses the project’s Joukowski image and pullback
theorems. The error uses the project’s product Gauss bound. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Quadrature

open LengthMap Set Complex MeasureTheory ThinPartEllipseDomain ThinPartVertexGaussTensor
open KYBall.KYNativeZQuadrature (Rule Slice sliceError)
open Reference Extension EllipseBounds
open Density (HC oc)
open TrialRows (Piece)
open scoped BigOperators

variable (H : HalfLengths)

/-- what the slices use at one point: bounds `c`, `j`, `o` of cofactors, density and weight, and `t` of the nine functions -/
structure Cell (s : Piece) (r v : ℂ) (t : Fin 3 → ℝ × ℝ × ℝ) (o c j : ℝ) : Prop where
  c1 : ‖(HC H s r v).c (HC H s r v).v (HC H s r v).v‖ ≤ c
  c2 : ‖(HC H s r v).c (HC H s r v).u (HC H s r v).v‖ ≤ c
  c3 : ‖(HC H s r v).c (HC H s r v).u (HC H s r v).u‖ ≤ c
  j1 : ‖(HC H s r v).j‖ ≤ j
  o1 : ‖oc s r‖ ≤ o
  e1 : ∀ k i, LeT (t k) (E k i s r v)
  w1 : 0 < (HC H s r v).W.re
  d1 : (HC H s r v).D ≠ 0
variable {H}
theorem cell_of {s : Piece} {r v : ℂ} {t : Fin 3 → ℝ × ℝ × ℝ} {o c j m n e s' δ : ℝ} (h : (HC H s r v).Bounds m n e s') (he : 0 < e) (hs : 0 ≤ s') (hδ : 0 < δ) (hD : δ ≤ ‖(HC H s r v).D‖)
    (ho : ‖oc s r‖ ≤ o) (hE : ∀ k i, LeT (t k) (E k i s r v)) (hc : n * (s' + m / e) / δ ≤ c) (hj : n / e ^ 3 ≤ j) : Cell H s r v t o c j :=
  ⟨(h.c_le he hs hδ hD h.v h.v).trans hc, (h.c_le he hs hδ hD h.u h.v).trans hc, (h.c_le he hs hδ hD h.u h.u).trans hc, (h.j_le he).trans hj, ho, hE,
    lt_of_lt_of_le (by positivity) h.low, norm_pos_iff.1 (hδ.trans_le hD)⟩
theorem cell_r (hH : H.Long) (j : Fin 3) {r : ℂ} (hr : r ∈ ellipse 0 1 2) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Cell H (some j) r v br 1 1335 512 :=
  cell_of ((hH.sizes j).bounds_r hH hr hv (hH.low_r j hr hv).1) (by norm_num) (by norm_num) (by norm_num) ((hH.sizes j).D_r hH hr hv) (by simp [oc]) (fun k i => E_r k i j hr hv) (by norm_num) (by norm_num)
theorem cell_v (hH : H.Long) (j : Fin 3) {v : ℂ} (hv : v ∈ ellipse 0 1 2) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : Cell H (some j) r v bv 1 1120 329 :=
  cell_of ((hH.sizes j).bounds_v hH hv hr (hH.low_v j hv hr).1) (by norm_num) (by norm_num) (by norm_num) ((hH.sizes j).D_v hH hv hr) (by simp [oc]) (fun k i => E_v k i j hv hr) (by norm_num) (by norm_num)
theorem cell_t {r v : ℂ} (h : HalfLengths.Good r v) : Cell H none r v bt (9 / 8) 111 399 :=
  cell_of (h.both H).1 (by norm_num) (by norm_num) (by norm_num) (H.tri_D_ge r v) h.weight (fun k i => E_t k i h) (by norm_num) (by norm_num)

/-! ## The rule for a family of four integrands -/

/-- a family of integrands with an extension, analytic where the columns are and bounded in the cells -/
structure Fam (H : HalfLengths) (f : Piece → ℝ × ℝ → ℝ) (g : Piece → ℂ → ℂ → ℂ) : Prop where
  co : ∀ s, ContinuousOn (f s) closedSq
  re : ∀ s, ∀ x ∈ closedSq, g s x.1 x.2 = (f s x : ℂ)
  an : ∀ s {r v : ℂ → ℂ} {w : ℂ}, AnalyticAt ℂ (fun t => oc s (r t)) w → Cols.Analytic (fun t => HC H s (r t) (v t)) w → (∀ k i, CJ.An (fun t => E k i s (r t) (v t)) w) →
    0 < (HC H s (r w) (v w)).W.re → (HC H s (r w) (v w)).D ≠ 0 → AnalyticAt ℂ (fun t => g s (r t) (v t)) w

/-- The product rule varies `r` while `v` stays in the real interval. -/
def radialSlice (hH : H.Long) {f : Piece → ℝ × ℝ → ℝ} {g : Piece → ℂ → ℂ → ℂ}
    (F : Fam H f g) {Mr Mt : ℝ}
    (br' : ∀ {s r v}, Cell H s r v br 1 1335 512 → ‖g s r v‖ ≤ Mr)
    (bt' : ∀ {s r v}, Cell H s r v bt (9 / 8) 111 399 → ‖g s r v‖ ≤ Mt)
    (s : Piece) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    Slice (fun r => f s (r, v)) 2 (s.elim Mt fun _ => Mr) := by
  refine sliceOf (fun r => g s r v) (fun r hr => F.re s (r, v) ⟨hr, hv⟩) (fun r hr => ?_) fun r hr => ?_
  · rcases s with _ | j
    · have c := cell_t (H := H) (HalfLengths.good_r hr hv)
      exact F.an none analyticAt_id (H.tri_analytic analyticAt_id analyticAt_const) (fun k i => E_an_none k i analyticAt_id analyticAt_const) c.w1 c.d1
    · have c := cell_r hH j hr hv
      exact F.an (some j) analyticAt_const (H.trp_analytic j analyticAt_id analyticAt_const (th_ellipse (H.pos j) (H.le j) hr).1)
        (fun k i => E_an_some k i j analyticAt_id analyticAt_const (th_ellipse (bolza.pos j) (bolza.le j) hr).1) c.w1 c.d1
  · rcases s with _ | j
    · exact bt' (cell_t (HalfLengths.good_r hr hv))
    · exact br' (cell_r hH j hr hv)

/-- The product rule varies `v` while `r` stays in the real interval. -/
def transverseSlice (hH : H.Long) {f : Piece → ℝ × ℝ → ℝ} {g : Piece → ℂ → ℂ → ℂ}
    (F : Fam H f g) {Mv Mt : ℝ}
    (bv' : ∀ {s r v}, Cell H s r v bv 1 1120 329 → ‖g s r v‖ ≤ Mv)
    (bt' : ∀ {s r v}, Cell H s r v bt (9 / 8) 111 399 → ‖g s r v‖ ≤ Mt)
    (s : Piece) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    Slice (fun v => f s (r, v)) 2 (s.elim Mt fun _ => Mv) := by
  refine sliceOf (fun v => g s r v) (fun v hv => F.re s (r, v) ⟨hr, hv⟩) (fun v hv => ?_) fun v hv => ?_
  · rcases s with _ | j
    · have c := cell_t (H := H) (HalfLengths.good_v hv hr)
      exact F.an none analyticAt_const (H.tri_analytic analyticAt_const analyticAt_id) (fun k i => E_an_none k i analyticAt_const analyticAt_id) c.w1 c.d1
    · have c := cell_v hH j hv hr
      exact F.an (some j) analyticAt_const (H.trp_analytic j analyticAt_const analyticAt_id (HalfLengths.cosh_square _ _)) (fun k i => E_an_some k i j analyticAt_const analyticAt_id (HalfLengths.cosh_square _ _)) c.w1 c.d1
  · rcases s with _ | j
    · exact bt' (cell_t (HalfLengths.good_v hv hr))
    · exact bv' (cell_v hH j hv hr)

theorem fam_error (hH : H.Long) {f : Piece → ℝ × ℝ → ℝ} {g : Piece → ℂ → ℂ → ℂ} (F : Fam H f g) (Q : Rule 23) {Mr Mv Mt : ℝ} (hr0 : 0 ≤ Mr) (hv0 : 0 ≤ Mv) (ht0 : 0 ≤ Mt)
    (br' : ∀ {s r v}, Cell H s r v br 1 1335 512 → ‖g s r v‖ ≤ Mr) (bv' : ∀ {s r v}, Cell H s r v bv 1 1120 329 → ‖g s r v‖ ≤ Mv) (bt' : ∀ {s r v}, Cell H s r v bt (9 / 8) 111 399 → ‖g s r v‖ ≤ Mt) :
    |(∑ s, ∫ x in openSq, f s x) - ∑ s, tensorRule (f s) 0 1 0 1 23 23 Q.nodes Q.weights Q.nodes Q.weights| ≤ 32 / 45 * (3 * Mr + 3 * Mv + 2 * Mt) / 4 ^ 22 := by
  have h0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : Piece) : 0 ≤ s.elim a fun _ => b := by cases s <;> assumption
  have one (s : Piece) : |(∫ x in openSq, f s x) - tensorRule (f s) 0 1 0 1 23 23 Q.nodes Q.weights Q.nodes Q.weights| ≤ sliceError 23 2 (s.elim Mt fun _ => Mr) + sliceError 23 2 (s.elim Mt fun _ => Mv) := by
    rw [integral_tensor (F.co s)]
    exact KYBall.KYNativeZQuadrature.square_error (f s) (F.co s) Q Q one_lt_two one_lt_two
      (h0 ht0 hr0 s) (h0 ht0 hv0 s)
      (radialSlice hH F br' bt' s) (transverseSlice hH F bv' bt' s)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => one s).trans (le_of_eq ?_))
  simp only [Fintype.sum_option, Fin.sum_univ_three, Option.elim, sliceError]; norm_num; ring

end Bolza.PaperSkeleton.IntegratedChart.TrialSlices.Quadrature
