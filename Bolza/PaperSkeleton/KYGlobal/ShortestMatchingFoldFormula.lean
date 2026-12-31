/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.DevelopedFoldCosts

/-! The fold distances in the ordered region are the developed seam lengths
when the half-twist representatives agree with the chart coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.ShortestMatchingFoldFormula

open Theta
open HyperbolicPants.Gluing (cuffIndex seamIndex)
open HyperbolicPolygons.Hexagon (hexagon_cosine)
open HyperbolicPolygons.Uniqueness (rotate rotate_length)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open PaperSkeleton.ShortestMatching.DevelopedFoldCosts (seamLength)
open PaperSkeleton.ShortestMatching.SeamPathDistance (developedCosh offset)
open scoped BigOperators

/-- The sign at a zero twist is the nonnegative representative's sign. -/
def foldSign (p : Point) (i : Fin 3) : ℝ :=
  if 0 ≤ p.ratios i then 1 else -1

theorem foldSign_spec (p : Point) (i : Fin 3) :
    (foldSign p i = 1 ∨ foldSign p i = -1) ∧
      p.ratios i = foldSign p i * |p.ratios i| := by
  by_cases hi : 0 ≤ p.ratios i
  · simp [foldSign, hi, abs_of_nonneg hi]
  · simp [foldSign, hi, abs_of_nonpos (le_of_not_ge hi)]

private theorem cuff_length (p : Point) (i : Fin 3) :
    (thetaHexagon p.lengths).length (cuffIndex i) = p.lengths.val i / 2 :=
  HyperbolicPants.Lengths.hexagon_length p.lengths.val p.lengths.property i

private theorem offset_eq (p : Point) (i : Fin 3) (far : Bool) :
    offset ((thetaHexagon p.lengths).length (cuffIndex i))
        (p.lengths.val i / 2 * p.ratios i) far =
      p.lengths.val i / 2 * (p.ratios i - if far then foldSign p i else 0) := by
  have ha : 0 < p.lengths.val i / 2 := half_pos (p.lengths.property i)
  rw [cuff_length]
  cases far
  · simp [offset]
  · change (if 0 ≤ p.lengths.val i / 2 * p.ratios i then
        p.lengths.val i / 2 * p.ratios i - p.lengths.val i / 2 else
        p.lengths.val i / 2 * p.ratios i + p.lengths.val i / 2) =
        p.lengths.val i / 2 * (p.ratios i - foldSign p i)
    by_cases hi : 0 ≤ p.ratios i
    · rw [if_pos (mul_nonneg ha.le hi), foldSign, if_pos hi]
      ring
    · rw [if_neg (not_le_of_gt (mul_neg_of_pos_of_neg ha (lt_of_not_ge hi))),
        foldSign, if_neg hi]
      ring

private theorem seam_cosh (p : Point) (i : Fin 3) :
    Real.cosh ((thetaHexagon p.lengths).length (seamIndex i)) =
      ((∑ k, Real.cosh (p.lengths.val k / 2)) - Real.cosh (p.lengths.val i / 2) -
        Real.cosh (p.lengths.val (i + 1) / 2) +
        Real.cosh (p.lengths.val i / 2) * Real.cosh (p.lengths.val (i + 1) / 2)) /
        (Real.sinh (p.lengths.val i / 2) * Real.sinh (p.lengths.val (i + 1) / 2)) := by
  have h := hexagon_cosine (rotate (thetaHexagon p.lengths) (cuffIndex i))
  have h₂ : cuffIndex i + 2 = cuffIndex (i + 1) := by fin_cases i <;> decide +kernel
  have h₄ : cuffIndex i + 4 = cuffIndex (i + 2) := by fin_cases i <;> decide +kernel
  simp only [rotate_length, add_zero, h₂, h₄, cuff_length] at h
  change _ = _ * _ * Real.cosh ((thetaHexagon p.lengths).length (seamIndex i)) - _ at h
  have hs (k : Fin 3) : 0 < Real.sinh (p.lengths.val k / 2) :=
    Real.sinh_pos_iff.mpr (half_pos (p.lengths.property k))
  apply (eq_div_iff (mul_pos (hs i) (hs (i + 1))).ne').mpr
  rw [mul_comm (Real.cosh _)]
  have hsum : (∑ k, Real.cosh (p.lengths.val k / 2)) =
      Real.cosh (p.lengths.val i / 2) + Real.cosh (p.lengths.val (i + 1) / 2) +
        Real.cosh (p.lengths.val (i + 2) / 2) := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · change _ = Real.cosh (p.lengths.val 1 / 2) + Real.cosh (p.lengths.val 2 / 2) +
        Real.cosh (p.lengths.val 0 / 2)
      ring
    · change _ = Real.cosh (p.lengths.val 2 / 2) + Real.cosh (p.lengths.val 0 / 2) +
        Real.cosh (p.lengths.val 1 / 2)
      ring
  rw [hsum]
  linarith only [h]

/-- The developed seam joins the two adjacent chart cuffs with the same
choices of endpoint, including a zero twist. -/
theorem seamLength_eq_foldDistance (p : Point) (i : Fin 3) (e f : Bool) :
    seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i e f =
      let a (k : Fin 3) := p.lengths.val k / 2
      let c (k : Fin 3) := Real.cosh (a k)
      let s (k : Fin 3) := Real.sinh (a k)
      let seamCosh := ((∑ k, c k) - c i - c (i + 1) + c i * c (i + 1)) / (s i * s (i + 1))
      let q := a i * (p.ratios i - if e then foldSign p i else 0)
      let r := a (i + 1) * (p.ratios (i + 1) - if f then foldSign p (i + 1) else 0)
      Real.arcosh (seamCosh * Real.cosh q * Real.cosh r + Real.sinh q * Real.sinh r) := by
  unfold seamLength developedCosh
  dsimp only
  rw [seam_cosh, offset_eq, offset_eq]

end Bolza.PaperSkeleton.KYGlobal.ShortestMatchingFoldFormula

#print axioms Bolza.PaperSkeleton.KYGlobal.ShortestMatchingFoldFormula.foldSign_spec
#print axioms Bolza.PaperSkeleton.KYGlobal.ShortestMatchingFoldFormula.seamLength_eq_foldDistance
