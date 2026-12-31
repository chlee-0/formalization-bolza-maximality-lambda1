/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutDistance

/-! The two clauses on minimal cuffs, with the same offsets and distances as `Admissible`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutScalar

open Theta
open KYGlobal.ShortestMatchingFoldFormula (foldSign foldSign_spec)
open AC0070FoldReadoutDistance (halfLength distance distance_reverse seamLength_eq_distance
  mirror_distance mirror_halfLength)
open DevelopedFoldCosts (seamLength)
open scoped BigOperators

/-- The sign, pair and cycle clauses of `ShortestMatching.Admissible`. -/
def FoldClauses (p : Point) : Prop :=
  ∃ sign : Triple,
    (∀ i, (sign i = 1 ∨ sign i = -1) ∧ p.ratios i = sign i * |p.ratios i|) ∧
    (∀ i j : Fin 3, i ≠ j → halfLength p i + halfLength p j ≤
      if sign i = sign j then
        distance p sign i j false true + distance p sign i j true false
      else distance p sign i j false false + distance p sign i j true true) ∧
    (∑ i, halfLength p i) ≤ ∑ i, distance p sign i (i + 1) false false

private theorem adjacent_or_reverse (i j : Fin 3) (h : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | decide +kernel

private theorem cyclic_pair (p : Point) (sign : Triple)
    (i : Fin 3)
    (hcross : halfLength p i + halfLength p (i + 1) ≤
      distance p sign i (i + 1) false true + distance p sign i (i + 1) true false)
    (hparallel : halfLength p i + halfLength p (i + 1) ≤
      distance p sign i (i + 1) false false + distance p sign i (i + 1) true true) :
    halfLength p i + halfLength p (i + 1) ≤
      if sign i = sign (i + 1) then
        distance p sign i (i + 1) false true + distance p sign i (i + 1) true false
      else distance p sign i (i + 1) false false + distance p sign i (i + 1) true true := by
  split
  · exact hcross
  · exact hparallel

/-- Read both native pairing estimates and the native cycle on the same point.
The canonical sign at zero is positive, and the inequalities allow ties. -/
theorem foldClauses_of_developed (p : Point)
    (hpairs : ∀ i : Fin 3,
      (p.lengths.val i / 2 + p.lengths.val (i + 1) / 2 ≤
        seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i false true +
        seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i true false) ∧
      (p.lengths.val i / 2 + p.lengths.val (i + 1) / 2 ≤
        seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i false false +
        seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i true true))
    (hcycle : (∑ i, p.lengths.val i / 2) ≤
      ∑ i, seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i false false) :
    FoldClauses p := by
  simp only [seamLength_eq_distance] at hpairs hcycle
  have hforward (i : Fin 3) := cyclic_pair p (foldSign p) i (hpairs i).1 (hpairs i).2
  refine ⟨foldSign p, foldSign_spec p, ?_, hcycle⟩
  intro i j hij
  rcases adjacent_or_reverse i j hij with rfl | hr
  · exact hforward i
  · subst i
    have h := hforward j
    by_cases hs : foldSign p j = foldSign p (j + 1)
    · rw [if_pos hs] at h
      rw [if_pos hs.symm, add_comm (halfLength p (j + 1))]
      simp only [distance_reverse p (foldSign p) j (j + 1)]
      exact h.trans_eq (add_comm _ _)
    · have hs' : foldSign p (j + 1) ≠ foldSign p j := Ne.symm hs
      rw [if_neg hs] at h
      rw [if_neg hs', add_comm (halfLength p (j + 1))]
      simpa only [distance_reverse p (foldSign p) j (j + 1)] using h

/-- Mirror the sign witness as well as the ratios. At zero either sign is valid. -/
theorem FoldClauses.mirror (p : Point) (hp : FoldClauses p) : FoldClauses p.mirror := by
  obtain ⟨sign, hsign, hpairs, hcycle⟩ := hp
  refine ⟨fun k => -sign k, ?_, ?_, ?_⟩
  · intro k
    have hk := (hsign k).2
    change (-sign k = 1 ∨ -sign k = -1) ∧ -p.ratios k = -sign k * |-p.ratios k|
    refine ⟨?_, by rw [abs_neg, neg_mul, ← hk]⟩
    rcases (hsign k).1 with hs | hs
    · exact Or.inr (by rw [hs])
    · exact Or.inl (by rw [hs, neg_neg])
  · intro i j hij
    simpa only [mirror_halfLength, mirror_distance, neg_inj] using hpairs i j hij
  · simpa only [mirror_halfLength, mirror_distance] using hcycle

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutScalar
