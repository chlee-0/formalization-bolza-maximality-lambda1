/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.IntegralMixedTransport

noncomputable section

namespace Bolza.KYBall.IntegralAlternating

open IntegralMixedTransport MeasureTheory
open scoped BigOperators

/-- The KY vanishing of alternating coefficients, with the two half turns, cycle, and quarter
turn on the native coordinate axes. The quarter turn equates the two orders of the first pair
at 2. -/
theorem coefficients_zero (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hAlt : ∀ i j k, C j i k = -C i j k)
    (hRot : ∀ (g : Rotation) i j k, C i j k =
      g.directionSign i * g.directionSign j * g.directionSign k *
        C (g.perm i) (g.perm j) (g.perm k)) (i j k : Fin 3) : C i j k = 0 := by
  have hc (a b c : Fin 3) : C a b c = C (a + 2) (b + 2) (c + 2) := by
    have h := hRot .cycle a b c
    simpa only [Rotation.directionSign, Rotation.det, Rotation.sign, Rotation.perm, one_mul]
      using h
  have hq : C 0 1 2 = C 1 0 2 := by
    simpa [Rotation.directionSign, Rotation.det, Rotation.sign, Rotation.perm] using
      hRot .quarter 0 1 2
  have h012 : C 0 1 2 = 0 := by linarith only [hq, hAlt 0 1 2]
  have h120 : C 1 2 0 = 0 := (hc 1 2 0).trans h012
  have h201 : C 2 0 1 = 0 := (hc 2 0 1).trans h120
  have hdiag (a b : Fin 3) : C a a b = 0 := by linarith only [hAlt a a b]
  have hrepeat (a b : Fin 3) (hab : a ≠ b) : C a b b = 0 := by
    have hx := hRot .halfX a b b
    have hz := hRot .halfZ a b b
    fin_cases a <;> fin_cases b <;> norm_num [Fin.ext_iff] at hab
    all_goals
      norm_num [Rotation.directionSign, Rotation.det, Rotation.sign, Rotation.perm] at hx hz
      apply CharZero.eq_neg_self_iff.mp
      first | exact hx | exact hz
  by_cases hij : i = j
  · subst j
    exact hdiag i k
  by_cases hjk : j = k
  · subst k
    exact hrepeat i j hij
  by_cases hik : i = k
  · subst k
    have hh := hAlt i j i
    rw [hrepeat j i (Ne.symm hij)] at hh
    linarith only [hh]
  have h102 : C 1 0 2 = 0 := (hAlt 0 1 2).trans (by rw [h012, neg_zero])
  have h210 : C 2 1 0 = 0 := (hAlt 1 2 0).trans (by rw [h120, neg_zero])
  have h021 : C 0 2 1 = 0 := (hAlt 2 0 1).trans (by rw [h201, neg_zero])
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.ext_iff] at hij <;> norm_num [Fin.ext_iff] at hjk <;>
    norm_num [Fin.ext_iff] at hik
  · exact h012
  · exact h021
  · exact h102
  · exact h120
  · exact h201
  · exact h210

theorem integral_expansion {Ω : Type*} [MeasurableSpace Ω] {vol : Measure Ω}
    (w : Fin 3 → Fin 3 → Ω → ℝ) (F : Fin 3 → Ω → ℝ)
    (hwF : ∀ i j k, Integrable (fun p => w i j p * F k p) vol)
    (x y z : Fin 3 → ℝ) :
    (∫ p, (∑ i, ∑ j, (x i * y j) * w i j p) * (∑ k, z k * F k p) ∂vol) =
      ∑ i, ∑ j, ∑ k, (x i * y j * z k) * (∫ p, w i j p * F k p ∂vol) := by
  have hterm (i j k : Fin 3) :
      Integrable (fun p => (x i * y j * z k) * (w i j p * F k p)) vol :=
    (hwF i j k).const_mul _
  have heq (p : Ω) :
      (∑ i, ∑ j, (x i * y j) * w i j p) * (∑ k, z k * F k p) =
        ∑ i, ∑ j, ∑ k, (x i * y j * z k) * (w i j p * F k p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [integral_congr_ae (ae_of_all _ heq),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hterm i j k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hterm i j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hterm i j k)]
  simp only [integral_const_mul]

end Bolza.KYBall.IntegralAlternating
