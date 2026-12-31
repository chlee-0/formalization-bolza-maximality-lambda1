/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.ClosedGeodesicsLengths
public import Bolza.PaperSkeleton.Reference
public import Bolza.ThinPartSurfaceLift
public import Bolza.ThinPartHyperbolicNormalForm
import Mathlib.Tactic.Ring

/-! Half the absolute trace of a lift of a deck transformation is the
hyperbolic cosine of half its translation length. On the reference surface,
the inclusion supplied by the witness lets us choose a lift in `lambdaB`. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.Fiber

open scoped UpperHalfPlane MatrixGroups
open ClosedGeodesics (translationLength axisData_nonempty)
open ThinPartUniformizingAction (nativeSL2 periodMatrix)
open ThinPartHyperbolicNormalForm (trace conjugate trace_conjugate)

set_option backward.isDefEq.respectTransparency false in
private theorem abs_trace_same_action (g h : SL(2, ℝ)) (he : nativeSL2 g = nativeSL2 h) :
    |trace g| = |trace h| := by
  rcases (ThinPartSurfaceLift.same_action_iff g h).mp he with hp | hn
  · rw [hp]
  · have ht : trace (-h) = -trace h := by
      change -(h 0 0) + -(h 1 1) = -(h 0 0 + h 1 1)
      ring
    rw [hn, ht, abs_neg]

set_option backward.isDefEq.respectTransparency false in
private theorem half_abs_trace_period (L : ℝ) :
    |trace (periodMatrix L)| / 2 = Real.cosh (L / 2) := by
  change |Real.exp (L / 2) + (Real.exp (L / 2))⁻¹| / 2 = _
  rw [Real.cosh_eq, ← Real.exp_neg, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]

/-- Each individual matrix lift gives the same length formula.
No homomorphic choice of lifts is needed. -/
theorem deck_trace (X : Model.Surface) (d : X.group) (hd : d ≠ 1)
    (g : SL(2, ℝ)) (hg : nativeSL2 g = (d : ℍ ≃ᵢ ℍ)) :
    |g 0 0 + g 1 1| / 2 = Real.cosh (translationLength X d / 2) := by
  obtain ⟨a⟩ := axisData_nonempty X d hd
  have he : nativeSL2 (conjugate g a.matrix) =
      nativeSL2 (periodMatrix (translationLength X d)) := by
    rw [conjugate, map_mul, map_mul, map_inv, hg]
    exact a.conjugacy
  change |trace g| / 2 = _
  rw [← trace_conjugate g a.matrix, abs_trace_same_action _ _ he]
  exact half_abs_trace_period _

/-- Every simple closed geodesic on the reference quotient has a matrix
representative in the Bolza group with the required absolute trace. -/
theorem geodesic_trace (B : Reference.BolzaWitness)
    (c : Geodesics.SimpleGeodesic (Reference.surface B)) :
    ∃ g : SL(2, ℝ), g ∈ BolzaQuaternionOrder.lambdaB ∧
      |g 0 0 + g 1 1| / 2 = Real.cosh (c.length / 2) := by
  obtain ⟨d, hd, _, hlen⟩ :=
    ClosedGeodesicsLengths.simpleGeodesic_length_eq_translation (Reference.surface B) c
  obtain ⟨g, hg, he⟩ := B.included d.property
  refine ⟨g, hg, ?_⟩
  rw [hlen]
  exact deck_trace (Reference.surface B) d hd g he

end Bolza.PaperSkeleton.BolzaFN.Fiber
