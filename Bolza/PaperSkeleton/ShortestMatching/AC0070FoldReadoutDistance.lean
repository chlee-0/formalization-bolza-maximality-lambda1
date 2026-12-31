/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.KYGlobal.ShortestMatchingFoldFormula

/-! Scalar reversals of the developed KY seam formula. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutDistance

open Theta
open DevelopedFoldCosts (seamLength)
open KYGlobal.ShortestMatchingFoldFormula (foldSign seamLength_eq_foldDistance)
open scoped BigOperators

abbrev halfLength (p : Point) (i : Fin 3) : ℝ := p.lengths.val i / 2

private def seamFactor (total ci cj si sj : ℝ) : ℝ :=
  (total - ci - cj + ci * cj) / (si * sj)

private def fromOffsets (C q r : ℝ) : ℝ :=
  Real.arcosh (C * Real.cosh q * Real.cosh r + Real.sinh q * Real.sinh r)

private def offset (p : Point) (sign : Triple) (i : Fin 3) (far : Bool) : ℝ :=
  halfLength p i * (p.ratios i - if far then sign i else 0)

/-- The signed seam distance with the given choices of endpoint. -/
def distance (p : Point) (sign : Triple) (i j : Fin 3) (e f : Bool) : ℝ :=
  let c (k : Fin 3) := Real.cosh (halfLength p k)
  let s (k : Fin 3) := Real.sinh (halfLength p k)
  fromOffsets (seamFactor (∑ k, c k) (c i) (c j) (s i) (s j))
    (offset p sign i e) (offset p sign j f)

private theorem seamFactor_reverse (total ci cj si sj : ℝ) :
    seamFactor total cj ci sj si = seamFactor total ci cj si sj := by
  have hn : total - cj - ci + cj * ci = total - ci - cj + ci * cj := by ring
  unfold seamFactor
  rw [hn, mul_comm sj si]

private theorem fromOffsets_reverse (C q r : ℝ) : fromOffsets C r q = fromOffsets C q r := by
  unfold fromOffsets
  exact congrArg Real.arcosh (by ring)

theorem distance_reverse (p : Point) (sign : Triple) (i j : Fin 3) (e f : Bool) :
    distance p sign j i f e = distance p sign i j e f := by
  let c (k : Fin 3) := Real.cosh (halfLength p k)
  let s (k : Fin 3) := Real.sinh (halfLength p k)
  let total : ℝ := ∑ k, c k
  let q := offset p sign i e
  let r := offset p sign j f
  change fromOffsets (seamFactor total (c j) (c i) (s j) (s i)) r q =
    fromOffsets (seamFactor total (c i) (c j) (s i) (s j)) q r
  exact (congrArg (fun C => fromOffsets C r q)
    (seamFactor_reverse total (c i) (c j) (s i) (s j))).trans
      (fromOffsets_reverse (seamFactor total (c i) (c j) (s i) (s j)) q r)

theorem seamLength_eq_distance (p : Point) (i : Fin 3) (e f : Bool) :
    seamLength p.lengths (fun k => p.lengths.val k / 2 * p.ratios k) i e f =
      distance p (foldSign p) i (i + 1) e f :=
  seamLength_eq_foldDistance p i e f

theorem mirror_halfLength (p : Point) (i : Fin 3) :
    halfLength p.mirror i = halfLength p i := rfl

private theorem mirror_offset (p : Point) (sign : Triple) (i : Fin 3) (far : Bool) :
    offset p.mirror (fun k => -sign k) i far = -offset p sign i far := by
  unfold offset
  rw [mirror_halfLength]
  change halfLength p i * (-p.ratios i - (if far then -sign i else 0)) = _
  cases far <;> simp <;> ring

private theorem fromOffsets_neg (C q r : ℝ) :
    fromOffsets C (-q) (-r) = fromOffsets C q r := by
  simp only [fromOffsets, Real.cosh_neg, Real.sinh_neg, neg_mul_neg]

theorem mirror_distance (p : Point) (sign : Triple) (i j : Fin 3) (e f : Bool) :
    distance p.mirror (fun k => -sign k) i j e f = distance p sign i j e f := by
  simp only [distance, mirror_halfLength, mirror_offset, fromOffsets_neg]

end Bolza.PaperSkeleton.ShortestMatching.AC0070FoldReadoutDistance
