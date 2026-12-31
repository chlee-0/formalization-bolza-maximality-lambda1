/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TwoPath
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TwoPathAdmissible

open Real
open FoldDistance
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open scoped BigOperators

private theorem signed_opposite (C x y : ℝ) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hopp : s * t = -1) :
    distance C (s * x) (t * y) = distance C x (-y) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num at hopp <;> norm_num [distance, argument, cosh_neg, sinh_neg] <;> congr 1 <;> ring

private theorem signed_product {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hne : s ≠ t) :
    s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at hne <;> norm_num

private theorem sign_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- The sign witness of admissibility selects the two crossing costs.
The supplied sign witness also applies at zero twist. -/
theorem necessary (p : Point) (hp : Admissible p) (i : Fin 3) :
    let a (j : Fin 3) := p.lengths.val j / 2
    let C := seam (a i) (a (i + 1)) (a (i + 2))
    ∃ same : Bool, a i + a (i + 1) ≤ TwoPath.costs same C (a i) (a (i + 1))
      |p.ratios i| |p.ratios (i + 1)| := by
  let a (j : Fin 3) := p.lengths.val j / 2
  let c (j : Fin 3) := cosh (a j)
  let j := i + 1
  let k := i + 2
  let C := seam (a i) (a j) (a k)
  have hij : i ≠ j := by fin_cases i <;> decide
  obtain ⟨sign, hsign, hpair, _⟩ := hp.2.2.2.2.2
  have h := hpair i j hij
  let f (r : Fin 3) (far : Bool) := a r * (p.ratios r - if far then sign r else 0)
  let D := ((∑ r, c r) - c i - c j + c i * c j) / (sinh (a i) * sinh (a j))
  change a i + a j ≤ if sign i = sign j then
    distance D (f i false) (f j true) + distance D (f i true) (f j false)
    else distance D (f i false) (f j false) + distance D (f i true) (f j true) at h
  have hsum : (∑ r, c r) - c i - c j = c k := by
    dsimp only [j, k]
    simp only [Fin.sum_univ_three]
    fin_cases i
    · change c 0 + c 1 + c 2 - c 0 - c 1 = c 2
      ring
    · change c 0 + c 1 + c 2 - c 1 - c 2 = c 0
      ring
    · change c 0 + c 1 + c 2 - c 2 - c 0 = c 1
      ring
  have hD : D = C := by
    dsimp only [D, C, seam]
    rw [hsum]
  have hnear (r : Fin 3) : f r false = sign r * (a r * |p.ratios r|) := by
    dsimp only [f]
    simp only [Bool.false_eq_true, if_false, sub_zero]
    nth_rw 1 [(hsign r).2]
    ring
  have hfar (r : Fin 3) : f r true = (-sign r) * (a r * (1 - |p.ratios r|)) := by
    dsimp only [f]
    simp only [if_true]
    nth_rw 1 [(hsign r).2]
    ring
  by_cases heq : sign i = sign j
  · refine ⟨true, ?_⟩
    change _ ≤ TwoPath.costs true C (a i) (a j) |p.ratios i| |p.ratios j|
    rw [if_pos heq, hD, hnear i, hfar j, hfar i, hnear j] at h
    have hsij : sign i * -sign j = -1 := by
      rw [← heq, mul_neg, sign_sq (hsign i).1]
    have hsji : -sign i * sign j = -1 := by
      rw [← heq, neg_mul, sign_sq (hsign i).1]
    have hneg (r : Fin 3) : -sign r = 1 ∨ -sign r = -1 := by
      rcases (hsign r).1 with hr | hr <;> simp [hr]
    rw [signed_opposite C _ _ (hsign i).1 (hneg j) hsij,
      signed_opposite C _ _ (hneg i) (hsign j).1 hsji] at h
    simpa only [TwoPath.costs, if_true] using h
  · refine ⟨false, ?_⟩
    change _ ≤ TwoPath.costs false C (a i) (a j) |p.ratios i| |p.ratios j|
    rw [if_neg heq, hD, hnear i, hnear j, hfar i, hfar j] at h
    have hsij := signed_product (hsign i).1 (hsign j).1 heq
    have hneg (r : Fin 3) : -sign r = 1 ∨ -sign r = -1 := by
      rcases (hsign r).1 with hr | hr <;> simp [hr]
    have hprod : -sign i * -sign j = -1 := by rw [neg_mul_neg, hsij]
    rw [signed_opposite C _ _ (hsign i).1 (hsign j).1 hsij,
      signed_opposite C _ _ (hneg i) (hneg j) hprod] at h
    simpa only [TwoPath.costs, Bool.false_eq_true, if_false] using h

/-- A two-path test at lower half-length and absolute twist endpoints
rules out an admissible point in the indicated length and twist ranges. -/
theorem excludes (p : Point) (hp : Admissible p) (i : Fin 3) {A B X e f : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hAi : A ≤ p.lengths.val i / 2) (hBj : B ≤ p.lengths.val (i + 1) / 2)
    (hX : cosh (p.lengths.val (i + 2) / 2) ≤ X)
    (he : e ≤ |p.ratios i|) (hf : f ≤ |p.ratios (i + 1)|)
    (htest : TwoPath.score ((X + cosh A * cosh B) / (sinh A * sinh B))
      (A / 2) (B / 2) (A * (1 / 2 - e)) (B * (1 / 2 - f)) <
        cosh ((A + B) / 2)) : False := by
  let a (j : Fin 3) := p.lengths.val j / 2
  let C := seam (a i) (a (i + 1)) (a (i + 2))
  let R := (X + cosh A * cosh B) / (sinh A * sinh B)
  have hC : 1 ≤ C := one_le_seam (half_pos (p.lengths.property i))
    (half_pos (p.lengths.property (i + 1))) _
  have hCR : C ≤ R := seam_le_upper hA hB hAi hBj hX
  have hv := abs_le.mpr (hp.2.2.2.1 i)
  have hw := abs_le.mpr (hp.2.2.2.1 (i + 1))
  obtain ⟨same, h⟩ := necessary p hp i
  have hab := TwoPath.necessary_at_lower_lengths same hC hCR hAi hBj
    (abs_nonneg _) (hv.trans (by norm_num)) (abs_nonneg _) (hw.trans (by norm_num)) h
  exact TwoPath.excludes same (hC.trans hCR) hA.le hB.le hv hw he hf hab htest

end Bolza.KYFiniteReplay.TwoPathAdmissible

#print axioms Bolza.KYFiniteReplay.TwoPathAdmissible.necessary
#print axioms Bolza.KYFiniteReplay.TwoPathAdmissible.excludes
