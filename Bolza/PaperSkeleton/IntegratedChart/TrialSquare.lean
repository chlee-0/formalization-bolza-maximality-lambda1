/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Native
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Rows
import Bolza.KYFiniteReplay.TrialTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Native square identity and exact-area centering for the KY trial.
The even block is shifted at every real value of the shift. The odd
block uses its unshifted bound. See the theta deficit and
the centred deficit bound of KY. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare

open TrialRows (Piece Plane)
open LengthMap (openSq)
open MeasureTheory
open KYFiniteReplay.Analytic (Coefficients Lower lowerEntry eval trialColumn)
open KYFiniteReplay.Basic (Trial)
open PaperSkeleton.Theta (Triple)
open Base Integral

private theorem integrable_quadratic {n : ℕ} (R : Lower n → Piece → Plane → ℝ) (y : Fin n → ℝ)
    (h : ∀ e s, IntegrableOn (R e s) openSq) (s : Piece) :
    IntegrableOn (fun x => quadratic (fun e => R e s x) y) openSq := by
  unfold quadratic
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((h (lowerEntry i j) s).const_mul (y i)).mul_const (y j)

private theorem int4_quadratic {n : ℕ} (R : Lower n → Piece → Plane → ℝ) (y : Fin n → ℝ)
    (h : ∀ e s, IntegrableOn (R e s) openSq) :
    Int4 (fun s x => quadratic (fun e => R e s x) y) = quadratic (fun e => Int4 (R e)) y := by
  have hterm (i j : Fin n) (s : Piece) :
      IntegrableOn (fun x => (y i * y j) * R (lowerEntry i j) s x) openSq :=
    (h (lowerEntry i j) s).const_mul _
  have hEq :
      Int4 (fun s x => quadratic (fun e => R e s x) y) =
        Int4 (fun s x => ∑ i, ∑ j, (y i * y j) * R (lowerEntry i j) s x) := by
    refine int4_congr fun s => Filter.Eventually.of_forall fun x => ?_
    unfold quadratic
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hEq, int4_sum _ (fun i s => integrable_finsetSum _ fun j _ => hterm i j s)]
  unfold quadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int4_sum _ (hterm i)]
  exact Finset.sum_congr rfl fun j _ =>
    (int4_mul (y i * y j) (R (lowerEntry i j))).trans (by ring)

private theorem integrable_mean (H : Fin 5 → Piece → Plane → ℝ) (y : Fin 5 → ℝ)
    (h : ∀ i s, IntegrableOn (H i s) openSq) (s : Piece) :
    IntegrableOn (fun x => mean (fun i => H i s x) y) openSq := by
  unfold mean
  exact integrable_finsetSum _ fun i _ => (h i s).const_mul (y i)

theorem int4_mean (H : Fin 5 → Piece → Plane → ℝ) (y : Fin 5 → ℝ)
    (h : ∀ i s, IntegrableOn (H i s) openSq) :
    Int4 (fun s x => mean (fun i => H i s x) y) = mean (fun i => Int4 (H i)) y := by
  unfold mean
  rw [int4_sum _ (fun i s => (h i s).const_mul (y i))]
  exact Finset.sum_congr rfl fun i _ => int4_mul (y i) (H i)

/-- The exact integral of the even form `dR`, with its shift retained. -/
theorem even_integral (l : Fin 3 → ℝ) (y : Fin 5 → ℝ) (c : ℝ)
    (hQ : ∀ (e : Lower 5) s, IntegrableOn (TrialRows.quadraticEntry l (.inl e) s) openSq)
    (hM : ∀ i s, IntegrableOn (TrialRows.meanEntry l i s) openSq)
    (hA : ∀ s, IntegrableOn (areaDensity l s) openSq) :
    Int4 (evenShift l y c) =
      quadratic (fun e => exactQuadraticRows l (.inl e)) y +
        (2 * threshold * c) * mean (exactMeanRows l) y -
          (threshold * c ^ 2) * Int4 (fun s x => 2 * areaDensity l s x) := by
  let q (s : Piece) (x : Plane) := quadratic (fun e => TrialRows.quadraticEntry l (.inl e) s x) y
  let m (s : Piece) (x : Plane) := mean (fun i => TrialRows.meanEntry l i s x) y
  let a (s : Piece) (x : Plane) := 2 * areaDensity l s x
  have hq (s : Piece) : IntegrableOn (q s) openSq := integrable_quadratic _ y hQ s
  have hm (s : Piece) : IntegrableOn (fun x => (2 * threshold * c) * m s x) openSq :=
    (integrable_mean _ y hM s).const_mul _
  have ha (s : Piece) : IntegrableOn (fun x => (threshold * c ^ 2) * a s x) openSq :=
    ((hA s).const_mul 2).const_mul _
  have hAdd :
      Int4 (fun s x => q s x + (2 * threshold * c) * m s x) =
        Int4 q + Int4 (fun s x => (2 * threshold * c) * m s x) :=
    int4_add hq hm
  have hQread : Int4 q = quadratic (fun e => exactQuadraticRows l (.inl e)) y :=
    int4_quadratic _ y hQ
  have hMread : Int4 m = mean (exactMeanRows l) y := int4_mean _ y hM
  calc
    _ = Int4 (fun s x => q s x + (2 * threshold * c) * m s x - (threshold * c ^ 2) * a s x) :=
      int4_congr fun s => Filter.Eventually.of_forall fun x => Rows.even_density l s x y c
    _ = Int4 (fun s x => q s x + (2 * threshold * c) * m s x) -
        Int4 (fun s x => (threshold * c ^ 2) * a s x) :=
      int4_sub (f := fun s x => q s x + (2 * threshold * c) * m s x)
        (fun s => ((hq s).add (hm s)).congr (Filter.Eventually.of_forall fun _ => rfl)) ha
    _ = _ := by
      rw [hAdd, int4_mul (2 * threshold * c) m, int4_mul (threshold * c ^ 2) a, hQread, hMread]

/-- The exact integral of the odd form `gR` has no mean term. -/
theorem odd_integral (l : Fin 3 → ℝ) (y : Fin 3 → ℝ)
    (hQ : ∀ (e : Lower 3) s, IntegrableOn (TrialRows.quadraticEntry l (.inr e) s) openSq) :
    Int4 (oddUnshifted l y) = quadratic (fun e => exactQuadraticRows l (.inr e)) y := by
  rw [int4_congr (f := oddUnshifted l y)
    (fun s => Filter.Eventually.of_forall (fun x => Rows.odd_density l s x y))]
  exact int4_quadratic (fun e => TrialRows.quadraticEntry l (.inr e)) y hQ

/-- The native shifted sum contracts all 21 quadratic and five mean rows.
The positive and reflected sheets use the same signed trial column. -/
theorem native_shifted_rows {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} (u : Triple) (z : Trial)
    (S : Native.Sheet μ l (trialColumn u z) false) (T : Native.Sheet ν l (trialColumn u z) true)
    (hQ : ∀ e s, IntegrableOn (TrialRows.quadraticEntry l e s) openSq)
    (hM : ∀ i s, IntegrableOn (TrialRows.meanEntry l i s) openSq)
    (hA : ∀ s, IntegrableOn (areaDensity l s) openSq)
    (hArea : Int4 (fun s x => 2 * areaDensity l s x) = 2 * Real.pi)
    (c : ℝ)
    (hs : Integrable (fun p => S.energy p - threshold * (S.value p - c) ^ 2) μ)
    (ht : Integrable (fun p => T.energy p - threshold * (T.value p - c) ^ 2) ν) :
    (∫ p, (S.energy p - threshold * (S.value p - c) ^ 2) ∂μ) +
        (∫ p, (T.energy p - threshold * (T.value p - c) ^ 2) ∂ν) =
      quadratic (fun e => exactQuadraticRows l (.inl e)) (fun i => trialColumn u z (.inl i)) +
        quadratic (fun e => exactQuadraticRows l (.inr e)) (fun i => trialColumn u z (.inr i)) +
        (2 * threshold * c) * mean (exactMeanRows l) (fun i => trialColumn u z (.inl i)) -
        (threshold * c ^ 2) * (2 * Real.pi) := by
  let a : Fin 5 → ℝ := fun i => trialColumn u z (.inl i)
  let b : Fin 3 → ℝ := fun i => trialColumn u z (.inr i)
  have he (s : Piece) : IntegrableOn (evenShift l a c s) openSq := by
    have q := integrable_quadratic (fun e => TrialRows.quadraticEntry l (.inl e)) a
      (fun e => hQ (.inl e)) s
    have m := (integrable_mean (TrialRows.meanEntry l) a hM s).const_mul (2 * threshold * c)
    have area := ((hA s).const_mul 2).const_mul (threshold * c ^ 2)
    exact ((q.add m).sub area).congr (Filter.Eventually.of_forall fun x =>
      (Rows.even_density l s x a c).symm)
  have ho (s : Piece) : IntegrableOn (oddUnshifted l b s) openSq :=
    (integrable_quadratic (fun e => TrialRows.quadraticEntry l (.inr e)) b
      (fun e => hQ (.inr e)) s).congr
        (Filter.Eventually.of_forall fun x => (Rows.odd_density l s x b).symm)
  rw [Native.shifted_two_sheets u z S T c hs ht he ho, even_integral _ _ _ (fun e => hQ (.inl e)) hM hA,
    odd_integral _ _ (fun e => hQ (.inr e)), hArea]
  ring

theorem native_mean_rows {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} (u : Triple) (z : Trial)
    (S : Native.Sheet μ l (trialColumn u z) false) (T : Native.Sheet ν l (trialColumn u z) true)
    (hs : Integrable S.value μ) (ht : Integrable T.value ν)
    (hM : ∀ i s, IntegrableOn (TrialRows.meanEntry l i s) openSq) :
    (∫ p, S.value p ∂μ) + (∫ p, T.value p ∂ν) =
      mean (exactMeanRows l) (fun i => trialColumn u z (.inl i)) :=
  (Native.mean_two_sheets u z S T hs ht).trans (int4_mean _ _ hM)

private theorem integrable_zero_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E f : Ω → ℝ} (hE : Integrable E μ) (h₂ : Integrable (fun p => f p ^ 2) μ) :
    Integrable (fun p => E p - threshold * (f p - 0) ^ 2) μ :=
  (hE.sub (h₂.const_mul threshold)).congr
    (Filter.Eventually.of_forall fun p => by
      change E p - threshold * f p ^ 2 = E p - threshold * (f p - 0) ^ 2
      rw [sub_zero])

private theorem integral_unshifted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E f : Ω → ℝ} (hE : Integrable E μ) (h₂ : Integrable (fun p => f p ^ 2) μ) :
    (∫ p, (E p - threshold * f p ^ 2) ∂μ) =
      (∫ p, E p ∂μ) - threshold * (∫ p, f p ^ 2 ∂μ) :=
  (integral_sub hE (h₂.const_mul threshold)).trans
    (congrArg (fun t => (∫ p, E p ∂μ) - t) (integral_const_mul threshold (fun p => f p ^ 2)))

/-- The centered native deficit of the two supplied sheets as a contraction
of exact square rows. The two sheet means are added before squaring. -/
theorem native_centered_rows {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {l : Fin 3 → ℝ} (u : Triple) (z : Trial)
    (S : Native.Sheet μ l (trialColumn u z) false) (T : Native.Sheet ν l (trialColumn u z) true)
    (hQ : ∀ e s, IntegrableOn (TrialRows.quadraticEntry l e s) openSq)
    (hM : ∀ i s, IntegrableOn (TrialRows.meanEntry l i s) openSq)
    (hA : ∀ s, IntegrableOn (areaDensity l s) openSq)
    (hArea : Int4 (fun s x => 2 * areaDensity l s x) = 2 * Real.pi)
    (hsE : Integrable S.energy μ) (htE : Integrable T.energy ν)
    (hsM : Integrable S.value μ) (htM : Integrable T.value ν)
    (hs₂ : Integrable (fun p => S.value p ^ 2) μ)
    (ht₂ : Integrable (fun p => T.value p ^ 2) ν) :
    ((∫ p, S.energy p ∂μ) + (∫ p, T.energy p ∂ν)) -
        threshold * ((∫ p, S.value p ^ 2 ∂μ) + (∫ p, T.value p ^ 2 ∂ν)) +
        threshold * ((∫ p, S.value p ∂μ) + (∫ p, T.value p ∂ν)) ^ 2 / (2 * Real.pi) =
      quadratic (fun e => exactQuadraticRows l (.inl e)) (fun i => trialColumn u z (.inl i)) +
        quadratic (fun e => exactQuadraticRows l (.inr e)) (fun i => trialColumn u z (.inr i)) +
        threshold * (mean (exactMeanRows l) (fun i => trialColumn u z (.inl i))) ^ 2 / (2 * Real.pi) := by
  have h := native_shifted_rows u z S T hQ hM hA hArea 0
    (integrable_zero_shift hsE hs₂) (integrable_zero_shift htE ht₂)
  simp only [sub_zero, mul_zero, zero_mul, add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
  rw [integral_unshifted hsE hs₂, integral_unshifted htE ht₂] at h
  rw [native_mean_rows u z S T hsM htM hM]
  have hsplit :
      ((∫ p, S.energy p ∂μ) + (∫ p, T.energy p ∂ν)) -
          threshold * ((∫ p, S.value p ^ 2 ∂μ) + (∫ p, T.value p ^ 2 ∂ν)) =
        ((∫ p, S.energy p ∂μ) - threshold * (∫ p, S.value p ^ 2 ∂μ)) +
          ((∫ p, T.energy p ∂ν) - threshold * (∫ p, T.value p ^ 2 ∂ν)) := by ring
  rw [hsplit, h]

/-- Match the split contractions with the matrix and column read by the
replay, before any comparison of integral rows with table intervals. -/
theorem coefficients_contract (a : Coefficients) (ξ u : Triple) (z : Trial) :
    a.quadratic ξ (trialColumn u z) =
        quadratic (fun e => eval (a.P (.inl e)) ξ) (fun i => trialColumn u z (.inl i)) +
          quadratic (fun e => eval (a.P (.inr e)) ξ) (fun i => trialColumn u z (.inr i)) ∧
      a.mean ξ (trialColumn u z) =
        mean (fun i => eval (a.H i) ξ) (fun i => trialColumn u z (.inl i)) := by
  constructor
  · unfold Coefficients.quadratic Base.quadratic
    simp only [Fintype.sum_sum_type, Coefficients.matrix, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
  · unfold Coefficients.mean Base.mean
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact-area centering.
The bound on the odd integral stays at shift zero. The even inequality
retains every real shift up to the centering step. -/
theorem centered_le_of_exact (l : Fin 3 → ℝ) (u : Triple) (z : Trial)
    (U energy mass nativeMean PEven POdd H : ℝ) (hU : U < Real.pi)
    (hNative : ∀ c : ℝ,
      energy - threshold * mass + 2 * threshold * c * nativeMean -
        threshold * (2 * Real.pi) * c ^ 2 =
          Int4 (evenShift l (fun i => trialColumn u z (.inl i)) c) +
            Int4 (oddUnshifted l (fun i => trialColumn u z (.inr i))))
    (hEven : ∀ c : ℝ, Int4 (evenShift l (fun i => trialColumn u z (.inl i)) c) ≤
        PEven + 2 * threshold * c * H - threshold * (2 * Real.pi - 2 * U) * c ^ 2)
    (hOdd : Int4 (oddUnshifted l (fun i => trialColumn u z (.inr i))) ≤ POdd) :
    energy - threshold * mass + threshold * nativeMean ^ 2 / (2 * Real.pi) ≤
      PEven + POdd + threshold * H ^ 2 / (2 * Real.pi - 2 * U) := by
  apply KYFiniteReplay.TrialCentering.centered_le_of_shifts
    threshold (2 * Real.pi) U energy mass nativeMean (PEven + POdd) H
  · norm_num [threshold]
  · exact mul_pos two_pos Real.pi_pos
  · exact mul_lt_mul_of_pos_left hU two_pos
  · intro c
    rw [hNative c]
    exact (add_le_add (hEven c) hOdd).trans_eq (by ring)

/-- The signed rule-error interface uses the exact folded area. The
rule's area is used only in its all-shifts inequality. -/
theorem centered_le_of_rule (ruleArea Umodel U energy mass nativeMean
    ruleQuadratic ruleMean modelQuadratic modelMean quadraticError meanError P H : ℝ)
    (hU : Umodel ≤ U) (hBelow : U < Real.pi)
    (hQ : energy - threshold * mass = ruleQuadratic + quadraticError)
    (hM : nativeMean = ruleMean + meanError)
    (hP : modelQuadratic + quadraticError ≤ P) (hH : H = modelMean + meanError)
    (hRule : ∀ c : ℝ, ruleQuadratic + 2 * threshold * c * ruleMean - threshold * ruleArea * c ^ 2 ≤
      modelQuadratic + 2 * threshold * c * modelMean -
        threshold * (ruleArea - 2 * Umodel) * c ^ 2) :
    energy - threshold * mass + threshold * nativeMean ^ 2 / (2 * Real.pi) ≤
      P + threshold * H ^ 2 / (2 * Real.pi - 2 * U) :=
  KYFiniteReplay.TrialTable.centered_le_of_rule threshold (2 * Real.pi) ruleArea Umodel U
    energy mass nativeMean ruleQuadratic ruleMean modelQuadratic modelMean quadraticError meanError P H
    (by norm_num [threshold]) (mul_pos two_pos Real.pi_pos) hU (mul_lt_mul_of_pos_left hBelow two_pos)
    hQ hM hP hH hRule

/-- The surface pullback doubles the moments and the area. Its deficit
returns to the folded comparison with the factor `1/2`. -/
theorem half_surface_deficit (energy mass nativeMean : ℝ) :
    (1 / 2 : ℝ) * (2 * energy - threshold * (2 * mass) +
        threshold * (2 * nativeMean) ^ 2 / (4 * Real.pi)) =
      energy - threshold * mass + threshold * nativeMean ^ 2 / (2 * Real.pi) := by
  field_simp [Real.pi_ne_zero] <;> ring

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare
