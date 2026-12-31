/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSlices
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Integral
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rule
import Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.Area

/-! The fixed-vector Gauss estimates apply to the exact unshifted forms
used by the native trial centering argument. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin

open LengthMap (HalfLengths closedSq openSq op_sq op_open)
open TrialRows (Piece Plane)
open MeasureTheory
open TrialSlices (Sum4 form_error_even form_error_odd)
open TrialSlices.Integrands (gR cof_program)
open TrialSquare.Base (Int4 blockJet shiftedDensity threshold evenShift oddUnshifted kinetic)
open ThinPartVertexGaussTensor (affine affine_mem tensorRule quadrature)
open ThinPartVertexGaussModes (rule)
open KYBall.KYNativeZQuadrature (Rule)
open KYFiniteReplay.Analytic (Basis)

private theorem form_eq_density {n : ℕ} (b : Fin n → Basis) (y : Fin n → ℝ)
    (H : HalfLengths) (s : Piece) {x : Plane} (hx : x ∈ closedSq) :
    gR b y H s x = shiftedDensity H.len s x 2 (blockJet b y s x) 0 := by
  obtain ⟨c11, c12, c22, vol⟩ := cof_program H s hx
  simp only [gR, shiftedDensity, kinetic, threshold, blockJet, c11, c12, c22, vol,
    sub_zero, Prod.fst, Prod.snd]
  ring

private theorem comparison_congr (Q : Rule 23) {f g : Piece → Plane → ℝ}
    (h : ∀ s x, x ∈ closedSq → f s x = g s x) :
    TrialSlices.Int4 f = Int4 g ∧ Sum4 Q f = Sum4 Q g := by
  constructor
  · change Int4 f = Int4 g
    apply TrialSquare.Integral.int4_congr
    intro s
    filter_upwards [ae_restrict_mem (μ := volume)
      op_open.measurableSet] with x hx
    exact h s x (op_sq hx)
  · unfold Sum4 tensorRule quadrature rule
    refine Finset.sum_congr rfl fun s _ => ?_
    refine congrArg (fun a : ℝ => (1 - 0) / 2 * a) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun a => Q.weights i * a) ?_
    refine congrArg (fun a : ℝ => (1 - 0) / 2 * a) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun a => Q.weights j * a)
      (h s _ ⟨affine_mem 0 1 _ (by norm_num) (Q.nodes_mem i),
        affine_mem 0 1 _ (by norm_num) (Q.nodes_mem j)⟩)

/-- Gauss error for the unshifted even form in the native centering proof. -/
theorem even_error (H : HalfLengths) (hH : H.Long) (Q : Rule 23) (y : Fin 5 → ℝ) :
    |Int4 (evenShift H.len y 0) - Sum4 Q (evenShift H.len y 0)| ≤
      35 / 1000000 * ∑ i, y i ^ 2 := by
  have ⟨hi, hs⟩ := comparison_congr Q
    (g := evenShift H.len y 0) (fun s x hx => form_eq_density Sum.inl y H s hx)
  rw [← hi, ← hs]
  exact form_error_even hH Q y

/-- Gauss error for the odd form in the native centering proof. -/
theorem odd_error (H : HalfLengths) (hH : H.Long) (Q : Rule 23) (y : Fin 3 → ℝ) :
    |Int4 (oddUnshifted H.len y) - Sum4 Q (oddUnshifted H.len y)| ≤
      35 / 1000000 * ∑ i, y i ^ 2 := by
  have ⟨hi, hs⟩ := comparison_congr Q
    (g := oddUnshifted H.len y) (fun s x hx => form_eq_density Sum.inr y H s hx)
  rw [← hi, ← hs]
  exact form_error_odd hH Q y

open TrialTaylor.Rule (nodes nC tf nf cof_eq_program bas)
open TrialTaylor.Model (Nf form lc)
open TrialSquare.Base (areaDensity)
open TrialSquare.Integral (int4_congr int4_add int4_sub int4_mul int4_sum)
open TrialSlices.Integrands (gfam mfam mR mR_eq_meanEntry aR aR_co)

private theorem tensor_eq (f : Plane → ℝ) (Q : Rule 23) :
    tensorRule f 0 1 0 1 23 23 Q.nodes Q.weights Q.nodes Q.weights =
      ∑ i, ∑ j, Q.weights i / 2 * (Q.weights j / 2) *
        f ((1 + Q.nodes i) / 2, (1 + Q.nodes j) / 2) := by
  simp only [tensorRule, quadrature, rule, affine, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (1 - 0) / 2 * Q.nodes i + (0 + 1) / 2 = (1 + Q.nodes i) / 2 by ring,
    show (1 - 0) / 2 * Q.nodes j + (0 + 1) / 2 = (1 + Q.nodes j) / 2 by ring]
  ring

private theorem nodes_sum (H : HalfLengths) (Q : Rule 23)
    (F : (ℝ × ℝ × ℝ × ℝ) × Nf → ℝ) (f : Piece → Plane → ℝ)
    (h : ∀ s i j, let x := ((1 + Q.nodes i) / 2, (1 + Q.nodes j) / 2)
      F (TrialTaylor.Rule.cof H s x, tf Q.nodes Q.weights s i j) =
        Q.weights i / 2 * (Q.weights j / 2) * f s x) :
    ((nodes Q.nodes Q.weights H).map F).sum = Sum4 Q f := by
  have cell (s : Piece) :
      (((nC Q.nodes Q.weights H s).flatten).map F).sum =
        tensorRule (f s) 0 1 0 1 23 23 Q.nodes Q.weights Q.nodes Q.weights := by
    rw [tensor_eq, nC, List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn,
      List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => h s i j
  simp only [nodes, List.flatten_append, List.map_append, List.sum_append, cell, Sum4,
    Fintype.sum_option, Fin.sum_univ_three]
  ring

private theorem node_mem (Q : Rule 23) (i j : Fin 23) :
    ((1 + Q.nodes i) / 2, (1 + Q.nodes j) / 2) ∈ closedSq := by
  have bound (k : Fin 23) : (1 + Q.nodes k) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(Q.nodes_mem k).1], by linarith [(Q.nodes_mem k).2]⟩
  exact ⟨bound i, bound j⟩

private theorem even_index (i : Fin 5) : bas (0 + (i : ℕ)) = .inl i := by
  fin_cases i <;> rfl

private theorem odd_index (i : Fin 3) : bas (5 + (i : ℕ)) = .inr i := by
  fin_cases i <;> rfl

private theorem form_sum (H : HalfLengths) (Q : Rule 23) {n : ℕ}
    (o : ℕ) (b : Fin n → Basis) (hb : ∀ i : Fin n, bas (o + i) = b i)
    (y : Fin n → ℝ) (c : ℝ) :
    ((nodes Q.nodes Q.weights H).map (form o y c)).sum =
      Sum4 Q (fun s x => shiftedDensity H.len s x 2 (blockJet b y s x) c) := by
  refine nodes_sum H Q _ _ fun s i j => ?_
  dsimp only
  rw [cof_eq_program H s (node_mem Q i j)]
  simp only [form, lc, tf, nf, hb, shiftedDensity, kinetic, threshold, blockJet]
  ring

private theorem mean_sum (H : HalfLengths) (Q : Rule 23) (i : Fin 5) :
    ((nodes Q.nodes Q.weights H).map fun q => q.2.W * q.2.f i * q.1.2.2.2).sum =
      Sum4 Q (TrialRows.meanEntry H.len i) := by
  refine nodes_sum H Q _ _ fun s j k => ?_
  dsimp only
  rw [cof_eq_program H s (node_mem Q j k)]
  have hb := even_index i
  rw [zero_add] at hb
  simp only [tf, nf, hb, TrialRows.meanEntry, Prod.fst, Prod.snd]
  ring

private theorem forms_shift (ns : List ((ℝ × ℝ × ℝ × ℝ) × Nf)) (y : Fin 5 → ℝ) (c : ℝ) :
    (ns.map (form 0 y c)).sum = (ns.map (form 0 y 0)).sum +
      2 * threshold * c * ∑ i, y i * (ns.map fun q => q.2.W * q.2.f i * q.1.2.2.2).sum -
      threshold * c ^ 2 * (ns.map fun q => q.2.W * q.1.2.2.2).sum := by
  induction ns with
  | nil => simp
  | cons q ns ih =>
    have hmean : ∑ i, y i * (q.2.W * q.2.f i * q.1.2.2.2) =
        q.2.W * q.1.2.2.2 * lc 0 y q.2.f := by
      rw [lc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [zero_add]; ring
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, hmean, ih]
    simp only [form, threshold]
    ring

private theorem integrable_square {f : Plane → ℝ} (h : ContinuousOn f closedSq) :
    IntegrableOn f openSq :=
  (h.integrableOn_compact LengthMap.sq_compact).mono_set op_sq

private theorem even_shift_integral (H : HalfLengths) (y : Fin 5 → ℝ) (c : ℝ) :
    Int4 (evenShift H.len y c) = Int4 (evenShift H.len y 0) +
      2 * threshold * c * (∑ i, y i * Int4 (TrialRows.meanEntry H.len i)) -
      threshold * c ^ 2 * (2 * Real.pi) := by
  let f := evenShift H.len y 0
  let g (s : Piece) (x : Plane) := ∑ i, y i * TrialRows.meanEntry H.len i s x
  let a (s : Piece) (x : Plane) := 2 * areaDensity H.len s x
  have hf (s : Piece) : IntegrableOn (f s) openSq := by
    apply integrable_square
    exact ((gfam Sum.inl y H).co s).congr fun x hx => (form_eq_density Sum.inl y H s hx).symm
  have hm (i : Fin 5) (s : Piece) :
      IntegrableOn (TrialRows.meanEntry H.len i s) openSq := by
    rw [← funext (mR_eq_meanEntry i H s)]
    exact integrable_square ((mfam (.inl i) H).co s)
  have hg (s : Piece) : IntegrableOn (g s) openSq :=
    integrable_finsetSum _ fun i _ => (hm i s).const_mul (y i)
  have ha (s : Piece) : IntegrableOn (a s) openSq := by
    apply integrable_square
    exact (aR_co H s).congr fun x _ => by
      simp only [a, aR, areaDensity, TrialSlices.Integrands.cof, H.prog_Jl]
      ring
  have hp (s : Piece) (x : Plane) : evenShift H.len y c s x =
      f s x + (2 * threshold * c) * g s x - (threshold * c ^ 2) * a s x := by
    have hmean : g s x = 2 * areaDensity H.len s x * (blockJet Sum.inl y s x).1 := by
      simp only [g, TrialRows.meanEntry, areaDensity, blockJet, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hmean]
    simp only [f, a, evenShift, shiftedDensity, areaDensity]
    ring
  have harea : Int4 a = 2 * Real.pi := by
    simpa only [Int4, a, areaDensity, mul_assoc] using TrialPhysical.Area.square_area_eq_two_pi H
  have hsum : Int4 g = ∑ i, y i * Int4 (TrialRows.meanEntry H.len i) := by
    unfold g
    rw [int4_sum _ (fun i s => (hm i s).const_mul (y i))]
    exact Finset.sum_congr rfl fun i _ => int4_mul _ _
  have hAdd : Int4 (fun s x => f s x + (2 * threshold * c) * g s x) =
      Int4 f + Int4 (fun s x => (2 * threshold * c) * g s x) :=
    int4_add hf (fun s => (hg s).const_mul _)
  have hSub : Int4 (fun s x => f s x + (2 * threshold * c) * g s x -
      (threshold * c ^ 2) * a s x) =
      Int4 (fun s x => f s x + (2 * threshold * c) * g s x) -
        Int4 (fun s x => (threshold * c ^ 2) * a s x) :=
    int4_sub (fun s => (hf s).add ((hg s).const_mul _)) (fun s => (ha s).const_mul _)
  rw [int4_congr (fun s => Filter.Eventually.of_forall (hp s)),
    hSub, hAdd, int4_mul, int4_mul, hsum, harea]

/-- With the exact area, the rule's shift estimate transfers using a signed mean
correction that is independent of the trial vector and of the shift. -/
theorem exact_even (H : HalfLengths) (hH : H.Long) (Q : Rule 23)
    {P : (Fin 5 → ℝ) → ℝ} {m : Fin 5 → ℝ} {U ρ : ℝ}
    (hRule : ∀ (y : Fin 5 → ℝ) (c : ℝ),
      ((nodes Q.nodes Q.weights H).map (form 0 y c)).sum ≤
        P y - ρ * ∑ i, y i ^ 2 + 2 * threshold * c * ∑ i, y i * m i -
          threshold * c ^ 2 *
            (((nodes Q.nodes Q.weights H).map fun q => q.2.W * q.1.2.2.2).sum - 2 * U)) :
    ∃ e : Fin 5 → ℝ, (∀ i, |e i| ≤ 1 / 100000000) ∧
      ∀ (y : Fin 5 → ℝ) (c : ℝ), Int4 (evenShift H.len y c) ≤
        P y - (ρ - 35 / 1000000) * ∑ i, y i ^ 2 +
          2 * threshold * c * ∑ i, y i * (m i + e i) -
          threshold * c ^ 2 * (2 * Real.pi - 2 * U) := by
  refine ⟨fun i => Int4 (TrialRows.meanEntry H.len i) - Sum4 Q (TrialRows.meanEntry H.len i),
    fun i => TrialSlices.mean_error_rows hH Q i, fun y c => ?_⟩
  have hQuad := (abs_le.mp (even_error H hH Q y)).2
  have h := hRule y c
  have hZero : ((nodes Q.nodes Q.weights H).map (form 0 y 0)).sum =
      Sum4 Q (evenShift H.len y 0) :=
    form_sum H Q 0 Sum.inl even_index y 0
  rw [forms_shift, hZero] at h
  simp only [mean_sum H Q] at h
  rw [even_shift_integral]
  have hmean :
      ∑ i, y i * (m i + (Int4 (TrialRows.meanEntry H.len i) -
        Sum4 Q (TrialRows.meanEntry H.len i))) =
      (∑ i, y i * m i) + (∑ i, y i * Int4 (TrialRows.meanEntry H.len i)) -
        (∑ i, y i * Sum4 Q (TrialRows.meanEntry H.len i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmean]
  linarith only [h, hQuad]

/-- The odd form uses the same quadratic error bound with its shift fixed at zero. -/
theorem exact_odd (H : HalfLengths) (hH : H.Long) (Q : Rule 23)
    {P : (Fin 3 → ℝ) → ℝ} {ρ : ℝ}
    (hRule : ∀ y : Fin 3 → ℝ, ((nodes Q.nodes Q.weights H).map (form 5 y 0)).sum ≤
      P y - ρ * ∑ i, y i ^ 2) (y : Fin 3 → ℝ) :
    Int4 (oddUnshifted H.len y) ≤ P y - (ρ - 35 / 1000000) * ∑ i, y i ^ 2 := by
  have h := hRule y
  rw [form_sum H Q 5 Sum.inr odd_index] at h
  change Sum4 Q (oddUnshifted H.len y) ≤ _ at h
  exact (sub_le_iff_le_add.mp (abs_le.mp (odd_error H hH Q y)).2).trans
    ((add_le_add_right h _).trans_eq (by ring))

end Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin.even_error
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin.odd_error

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin.exact_even
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialQuadratureJoin.exact_odd
