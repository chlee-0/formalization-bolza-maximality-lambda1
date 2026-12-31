/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.MetricPants.BolzaSignedSeamDistance

/-! Distinct width-`9/16` neighborhoods of the signed banks have
disjoint images in the closed cut pants. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaSignedBandDisjoint

open Set Model Theta
open ActualCutInputs (CutInputs)
open ActualHexagonsClosure (ClosedPiece project)
open CutArcLift (signedBoundary)
open CutPieceCover (cutProject cutProject_eq_iff)
open LiftedSides (piece)
open SeamLiftTranslate (moveClosed cutProject_moveClosed)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open scoped UpperHalfPlane

/-- Points at distance at most `9/16` from distinct signed
banks cannot project to the same point in the closed cut. -/
theorem project_ne {X : GenusTwo} {l : Lengths}
    {D : PantsDecomposition X l} {b : Bool} {I : CutInputs D b} (P : CutPants I)
    (hLength : ∀ k, l.val k = WPLeaf.bolzaLength)
    {i j : Fin 3} (hij : i ≠ j) (u v p q : ClosedPiece D b I.z)
    (hu : project D b I.z u ∈ signedBoundary I.hz (I.q i))
    (hv : project D b I.z v ∈ signedBoundary I.hz (I.q j))
    (hp : dist u.val p.val ≤ (9 / 16 : ℝ)) (hq : dist q.val v.val ≤ (9 / 16 : ℝ)) :
    project D b I.z p ≠ project D b I.z q := by
  intro he
  let C := piece X.val (D.side b) I.z
  obtain ⟨k, hk⟩ := (cutProject_eq_iff X.val C q p).mp he.symm
  let v' := moveClosed X.val C k v
  have hv' : project D b I.z v' ∈ signedBoundary I.hz (I.q j) := by
    change cutProject X.val C (moveClosed X.val C k v) ∈ signedBoundary I.hz (I.q j)
    rw [cutProject_moveClosed]
    exact hv
  have hq' : dist p.val v'.val ≤ (9 / 16 : ℝ) := by
    change dist p.val ((k.val : ℍ ≃ᵢ ℍ) v.val) ≤ _
    rw [← hk, (k.val : ℍ ≃ᵢ ℍ).dist_eq]
    exact hq
  have hLt := BolzaSignedSeamDistance.distinct_banks_separated P hLength hij u v' hu hv'
  linarith only [dist_triangle u.val p.val v'.val, hp, hq', hLt]

end Bolza.PaperSkeleton.MetricPants.BolzaSignedBandDisjoint

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaSignedBandDisjoint.project_ne
