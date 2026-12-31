/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Nodes

/-! The Gauss rule of the block program is below the quadratic polynomial of the row `q`: join of
the block check, the identity and the table check. -/
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Bolza.PaperSkeleton.IntegratedChart.LengthMap Bolza.PaperSkeleton.IntegratedChart.LengthMap.HalfLengths
open Bolza.PaperSkeleton.IntegratedChart.LengthMap.Reduced (tR refSum total_eq pt)
open Bolza.KYBall.KYNativeZQuadrature (Rule)

/-- One row `(c, wlo, whi)` of the literal Legendre rule on `[-1, 1]`: the node is in `(c ± 1)/2^96` and the weight in `[wlo, whi]/2^48`. -/
def Fit (t : Int × Int × Int) (x w : ℝ) : Prop :=
  x ∈ Set.Ioo ((t.1 : ℝ) / 2 ^ 96 - 1 / 2 ^ 96) ((t.1 : ℝ) / 2 ^ 96 + 1 / 2 ^ 96) ∧ w ∈ Set.Icc ((t.2.1 : ℝ) / 2 ^ 48) ((t.2.2 : ℝ) / 2 ^ 48)
/-- balls for the node `(1 + x)/2` and the weight `w/2` -/
def rowBall (t : Int × Int × Int) : Ba × Ba :=
  (⟨(79228162514264337593543950336 + t.1) / ((131072 : Nat) : Int), 2⟩, ⟨(t.2.1 + t.2.2) * 1073741824, ((t.2.2 - t.2.1) * 1073741824).toNat⟩)

set_option maxRecDepth 4096 in
theorem rowBall_ok {t : Int × Int × Int} {x w : ℝ} (h : Fit t x w) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : In2 (rowBall t) ((1 + x) / 2, w / 2) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  refine ⟨?_, ?_, by linarith [hx.1], by linarith [hx.2]⟩
  · have f := abs_le.1 (fl (79228162514264337593543950336 + t.1) (d := 131072) (by norm_num))
    have scale_pos : (0 : ℝ) < 2 ^ 96 := pow_pos (by norm_num : (0 : ℝ) < 2) _
    have a := mul_lt_mul_of_pos_left a scale_pos
    have b := mul_lt_mul_of_pos_left b scale_pos
    rw [mul_sub, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at a; rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)] at b
    simp only [Ba.In, rowBall]; generalize (79228162514264337593543950336 + t.1) / ((131072 : ℕ) : ℤ) = z at *
    push_cast at f ⊢; rw [abs_le]; norm_num at a b ⊢; constructor <;> linarith [f.1, f.2]
  · have e : t.2.1 ≤ t.2.2 := by
      have := c.trans d; rw [div_le_div_iff_of_pos_right (by positivity)] at this; exact_mod_cast this
    rw [div_le_iff₀ (by positivity)] at c; rw [le_div_iff₀ (by positivity)] at d
    have g : ((((t.2.2 - t.2.1) * 1073741824).toNat : ℕ) : ℝ) = (t.2.2 - t.2.1) * 1073741824 := by
      have : (((t.2.2 - t.2.1) * 1073741824).toNat : ℤ) = (t.2.2 - t.2.1) * 1073741824 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    simp only [Ba.In, rowBall]; rw [g, abs_le]; push_cast; norm_num at c d ⊢; constructor <;> linarith

variable {n : ℕ} (nd wg : Fin n → ℝ)
noncomputable def cols : List (ℝ × ℝ) := List.ofFn fun i => ((1 + nd i) / 2, wg i / 2)

theorem tR_cols : tR nd wg = (cols nd wg).map fun p => (p.1, (cols nd wg).map (trE p)) := by rw [cols, List.map_ofFn, tR]; congr 1; funext i; rw [Function.comp_apply, List.map_ofFn]; rfl
theorem gR_cols : Reduced.gR nd wg = (cols nd wg).map fun p => (cols nd wg).map (tgE p) := by rw [cols, List.map_ofFn, Reduced.gR]; congr 1; funext i; rw [Function.comp_apply, List.map_ofFn]; rfl
theorem ref_cols (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1) : refSum nd wg = ((cols nd wg).map fun p => ((cols nd wg).map (trJ p)).sum + ((cols nd wg).map (tgJ p)).sum).sum := by
  rw [cols, List.map_ofFn, List.sum_ofFn, refSum, Fintype.sum_option, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx := Reduced.pt_mem hn i j
  have e (k : Fin 3) : bolza.J (some k) (pt nd i j) = bolza.J (some 0) (pt nd i j) := by
    have a := bolza.G_det (some k) hx; have b := bolza.G_det (some 0) hx; obtain ⟨g1, g2, g3⟩ := ref_G k hx
    rw [g1, g2, g3, b] at a; exact ((sq_eq_sq₀ (bolza.J_pos _ hx).le (bolza.J_pos _ hx).le).1 a).symm
  rw [e 1, e 2]; simp only [Function.comp_apply, trJ, tgJ, ω, Reduced.wt, pt]; ring

/-- the data of one row of the tables: node, trapezoid entries, triangle entries, lower bound of the area term in units `2^-80` -/
abbrev Dat := Int × List Nd × List Nd × Int
def Rows (ps : List (Ba × Ba)) (R : List Dat) : Prop := List.Forall₂ (fun p t => rowC ps p t.1 t.2.1 t.2.2.1 t.2.2.2 = true) ps R

variable {nd wg}
/-- **The integer tables enclose the real tables.** -/
theorem tables (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1) {ps : List (Ba × Ba)} (hp : List.Forall₂ In2 ps (cols nd wg)) {R : List Dat} (h : Rows ps R) :
    TabOk (R.map fun t => (t.1, t.2.1)) (tR nd wg) ∧ List.Forall₂ (List.Forall₂ Nd.ok) (R.map fun t => t.2.2.1) (Reduced.gR nd wg) ∧ ((R.map fun t => t.2.2.2).sum : ℤ) ≤ 2 ^ 80 * refSum nd wg := by
  rw [tR_cols, gR_cols, ref_cols nd wg hn]
  have key : ∀ (qs : List (Ba × Ba)) (cs : List (ℝ × ℝ)), List.Forall₂ In2 qs cs → ∀ R : List Dat, List.Forall₂ (fun p t => rowC ps p t.1 t.2.1 t.2.2.1 t.2.2.2 = true) qs R →
      TabOk (R.map fun t => (t.1, t.2.1)) (cs.map fun p => (p.1, (cols nd wg).map (trE p))) ∧ List.Forall₂ (List.Forall₂ Nd.ok) (R.map fun t => t.2.2.1) (cs.map fun p => (cols nd wg).map (tgE p)) ∧
        ((R.map fun t => t.2.2.2).sum : ℤ) ≤ 2 ^ 80 * (cs.map fun p => ((cols nd wg).map (trJ p)).sum + ((cols nd wg).map (tgJ p)).sum).sum := by
    intro qs cs hq; induction hq with
    | nil => intro R h; cases h; exact ⟨.nil, .nil, by simp⟩
    | cons a _ ih =>
      intro R h; cases h with
      | cons b bs =>
        obtain ⟨i1, i2, i3⟩ := ih _ bs; obtain ⟨j1, j2, j3, j4⟩ := rowC_ok hp a b
        refine ⟨.cons ⟨j1, a.2.2.1, a.2.2.2, j2⟩ i1, .cons j3 i2, ?_⟩
        simp only [List.map_cons, List.sum_cons]; push_cast at i3 ⊢; rw [mul_add]; exact add_le_add j4 i3
  exact key ps _ hp R h

/-- **From the block check to the Gauss rule of the program.** `Leg` is the literal rule; `σ` is an order of the nodes of `Q`. -/
theorem rule_le {n : ℕ} (Q : Rule n) (σ : Equiv.Perm (Fin n)) {Leg : List (Int × Int × Int)} (hL : List.Forall₂ (fun t i => Fit t (Q.nodes (σ i)) (Q.weights (σ i))) Leg (List.ofFn fun i : Fin n => i))
    {ps : List (Ba × Ba)} (hps : Leg.map rowBall = ps) {R : List Dat} (h : Rows ps R) {jB : ℤ} (hj : jB * 1099511627776 ≤ (R.map fun t => t.2.2.2).sum)
    {l : Fin 3 → ℝ} (l0 : ∀ i, 0 < l i) (l1 : ∀ i, l i ≤ 3.51) {A m : ℝ}
    (hT : ∀ tR gR, TabOk (R.map fun t => (t.1, t.2.1)) tR → List.Forall₂ (List.Forall₂ Nd.ok) (R.map fun t => t.2.2.1) gR → total l tR gR ≤ (A - (m - jB)) / 2 ^ 40) :
    programRule l Q Q ≤ (A - m) / 2 ^ 40 := by
  have hn : ∀ i, (Q.nodes ∘ σ) i ∈ Set.Icc (-1 : ℝ) 1 := fun i => Q.nodes_mem (σ i)
  have hc : List.Forall₂ In2 ps (cols (Q.nodes ∘ σ) (Q.weights ∘ σ)) := by
    rw [← hps, cols, show (List.ofFn fun i => ((1 + (Q.nodes ∘ σ) i) / 2, (Q.weights ∘ σ) i / 2)) = (List.ofFn fun i : Fin n => i).map fun i => ((1 + (Q.nodes ∘ σ) i) / 2, (Q.weights ∘ σ) i / 2) by rw [List.map_ofFn]; rfl,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hL.imp fun t i f => rowBall_ok f (Q.nodes_mem (σ i))
  obtain ⟨t1, t2, t3⟩ := tables hn hc h
  have b := hT _ _ t1 t2
  have e := total_eq (ofLen l l0 l1) Q σ; rw [ofLen_len] at e; rw [e] at b
  have hj : (jB : ℝ) * 1099511627776 ≤ ((R.map fun t => t.2.2.2).sum : ℤ) := by exact_mod_cast hj
  have hj := hj.trans t3
  rw [le_div_iff₀ (by positivity)] at b ⊢; norm_num at b hj ⊢; linarith

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.rule_le
