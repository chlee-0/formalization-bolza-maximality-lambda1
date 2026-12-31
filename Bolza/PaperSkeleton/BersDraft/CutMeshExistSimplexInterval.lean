/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.ThinPartCellCW
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexInterval

open Set Metric Convexity
open CutMeshCellRealization CutMeshEqualityPantsEdgeInterval ThinPartCellCW

private theorem interval_positive (t : EdgeDomain) :
    (edgeInterval t).val ∈ Ioo (0 : ℝ) 1 ↔ t ∈ positiveWeights := by
  rw [edgeInterval_val]
  change (0 < t.weights 1 ∧ t.weights 1 < 1) ↔ ∀ j, 0 < t.weights j
  constructor
  · intro h j
    fin_cases j
    · change 0 < t.weights 0
      linarith only [h.2, t.total_fin_two]
    · exact h.1
  · intro h
    exact ⟨h 1, by linarith only [h 0, t.total_fin_two]⟩

/-- The standard edge with positive weights on the literal CW unit ball. -/
theorem exists_simplexInterval :
    ∃ E : EdgeDomain ≃ₜ closedBall (0 : Fin 1 → ℝ) 1,
      ∀ t, (E t).val ∈ ball 0 1 ↔ t ∈ positiveWeights := by
  let N := intervalModel 0 1 zero_lt_one
  have hclosed (u : Fin 1 → ℝ) :
      u ∈ closedBall 0 1 ↔ N (oneCoordinates u) ∈ unitInterval := by
    have he := oneCoordinates.isometry.preimage_closedBall (0 : Fin 1 → ℝ) 1
    rw [oneCoordinates_zero] at he
    rw [← he]
    change oneCoordinates u ∈ closedBall 0 1 ↔ N (oneCoordinates u) ∈ unitInterval
    rw [Real.closedBall_eq_Icc]
    change oneCoordinates u ∈ Icc (0 - 1) (0 + 1) ↔
      intervalModel 0 1 zero_lt_one (oneCoordinates u) ∈ unitInterval
    rw [intervalModel_value]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  let H : closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ unitInterval :=
    (oneCoordinates.toHomeomorph.trans N).subtype hclosed
  refine ⟨edgeInterval.trans H.symm, fun t => ?_⟩
  let u := H.symm (edgeInterval t)
  have he : N (oneCoordinates u.val) = (edgeInterval t).val :=
    congrArg (fun v : unitInterval => v.val) (H.apply_symm_apply (edgeInterval t))
  have hb := oneCoordinates.isometry.preimage_ball (0 : Fin 1 → ℝ) 1
  rw [oneCoordinates_zero] at hb
  change u.val ∈ ball 0 1 ↔ _
  rw [← hb]
  change oneCoordinates u.val ∈ ball 0 1 ↔ _
  rw [intervalModel_ball 0 1 zero_lt_one, he]
  exact interval_positive t

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexInterval
