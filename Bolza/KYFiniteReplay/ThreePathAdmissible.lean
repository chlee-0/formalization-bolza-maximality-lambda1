/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.ThreePath
import Bolza.PaperSkeleton.KYGlobal.ShortestMatching

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ThreePathAdmissible

open FoldDistance
open Real
open PaperSkeleton.Theta (Point)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open scoped BigOperators

private theorem sinh_abs_eq (x : ℝ) : sinh |x| = |sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sinh_nonneg_iff.mpr hx)]
  · have h : sinh x ≤ 0 := by simpa only [sinh_zero] using sinh_le_sinh.mpr hx
    rw [abs_of_nonpos hx, abs_of_nonpos h, sinh_neg]

private theorem distance_le_absolute {C : ℝ} (hC : 1 ≤ C) (x y : ℝ) :
    distance C x y ≤ distance C |x| |y| := by
  apply (cosh_strictMonoOn.le_iff_le (distance_nonneg hC x y)
    (distance_nonneg hC |x| |y|)).mp
  rw [cosh_distance hC, cosh_distance hC]
  unfold argument
  rw [cosh_abs, cosh_abs, sinh_abs_eq, sinh_abs_eq, ← abs_mul]
  exact add_le_add (le_refl _) (le_abs_self _)

/-- The native cyclic inequality bounds the sum of the half-lengths by
the near-offset crossing costs evaluated at absolute twists. -/
theorem necessary (p : Point) (hp : Admissible p) :
    let a (i : Fin 3) := p.lengths.val i / 2
    let C (i : Fin 3) := seam (a i) (a (i + 1)) (a (i + 2))
    (∑ i, a i) ≤ ThreePath.costs C a (fun i => |p.ratios i|) := by
  let a (i : Fin 3) := p.lengths.val i / 2
  let c (i : Fin 3) := cosh (a i)
  let C (i : Fin 3) := seam (a i) (a (i + 1)) (a (i + 2))
  let D (i : Fin 3) := ((∑ j, c j) - c i - c (i + 1) + c i * c (i + 1)) /
    (sinh (a i) * sinh (a (i + 1)))
  have hDC (i : Fin 3) : D i = C i := by
    have hsum : (∑ j, c j) - c i - c (i + 1) = c (i + 2) := by
      simp only [Fin.sum_univ_three]
      fin_cases i
      · change c 0 + c 1 + c 2 - c 0 - c 1 = c 2
        ring
      · change c 0 + c 1 + c 2 - c 1 - c 2 = c 0
        ring
      · change c 0 + c 1 + c 2 - c 2 - c 0 = c 1
        ring
    dsimp only [D, C, seam]
    rw [hsum]
  have ha (i : Fin 3) : 0 < a i := half_pos (p.lengths.property i)
  have hC (i : Fin 3) : 1 ≤ C i := one_le_seam (ha i) (ha (i + 1)) _
  obtain ⟨sign, _, _, h⟩ := hp.2.2.2.2.2
  change (∑ i, a i) ≤ ∑ i, distance (D i)
      (a i * (p.ratios i - if false then sign i else 0))
      (a (i + 1) * (p.ratios (i + 1) - if false then sign (i + 1) else 0)) at h
  simp only [hDC, Bool.false_eq_true, ite_false, sub_zero] at h
  change (∑ i, a i) ≤ ThreePath.costs C a (fun i => |p.ratios i|)
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [abs_mul, abs_of_nonneg (ha i).le, abs_of_nonneg (ha (i + 1)).le] using
    distance_le_absolute (hC i) (a i * p.ratios i) (a (i + 1) * p.ratios (i + 1))

/-- Physical three-path exclusion from the real endpoint inequality
using lower half-length bounds and upper absolute twist bounds. -/
theorem excludes (p : Point) (hp : Admissible p) {A X h : Fin 3 → ℝ}
    (hA : ∀ i, 0 < A i) (hAl : ∀ i, A i ≤ p.lengths.val i / 2)
    (hX : ∀ i, cosh (p.lengths.val i / 2) ≤ X i)
    (hh : ∀ i, |p.ratios i| ≤ h i)
    (hTest : let R (i : Fin 3) := (X (i + 2) + cosh (A i) * cosh (A (i + 1))) /
        (sinh (A i) * sinh (A (i + 1)))
      (∑ i, argument (R i) (A i * h i) (A (i + 1) * h (i + 1))) <
        3 * cosh ((∑ i, A i) / 3)) : False := by
  let a (i : Fin 3) := p.lengths.val i / 2
  let C (i : Fin 3) := seam (a i) (a (i + 1)) (a (i + 2))
  let R (i : Fin 3) := (X (i + 2) + cosh (A i) * cosh (A (i + 1))) /
    (sinh (A i) * sinh (A (i + 1)))
  have hC (i : Fin 3) : 1 ≤ C i := one_le_seam (half_pos (p.lengths.property i))
    (half_pos (p.lengths.property (i + 1))) _
  have hCR (i : Fin 3) : C i ≤ R i :=
    seam_le_upper (hA i) (hA (i + 1)) (hAl i) (hAl (i + 1)) (hX (i + 2))
  have hLower := ThreePath.necessary_at_lower_lengths hC hCR hAl (fun i => abs_nonneg (p.ratios i))
    (fun i => abs_le.mpr (hp.2.2.2.1 i)) (necessary p hp)
  exact ThreePath.excludes (fun i => (hC i).trans (hCR i)) (fun i => (hA i).le)
    (fun i => abs_nonneg (p.ratios i)) hh hLower hTest

end Bolza.KYFiniteReplay.ThreePathAdmissible

#print axioms Bolza.KYFiniteReplay.ThreePathAdmissible.necessary
#print axioms Bolza.KYFiniteReplay.ThreePathAdmissible.excludes
