/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalAllChamberArcs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapPlacement

open Set Metric
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalDiskChambers

/-- Place one compact convex cap inside each of the already selected
chambers, with the same labels. -/
theorem exists_caps_in_labelled_chambers {I ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (label : I ↪ ChamberIndex p q r) :
    ∃ cap : I → Set ℂ, Pairwise (fun i j => Disjoint (cap i) (cap j)) ∧
      (∀ i, IsCompact (cap i) ∧ Convex ℝ (cap i) ∧ (interior (cap i)).Nonempty) ∧
      ∀ i, cap i ⊆ interior (closure (strictChamber p q r (label i).val)) := by
  classical
  let S (i : I) := closure (strictChamber p q r (label i).val)
  have hb (i : I) : ∃ (z : ℂ) (ε : ℝ), 0 < ε ∧ ball z ε ⊆ interior (S i) := by
    obtain ⟨z, hz⟩ := strictChamber_closure_interior_nonempty p q r (label i).val (label i).property
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    exact ⟨z, ε, hε, hsub⟩
  have hb' (i : I) : ∃ (z : ℂ) (ε : ℝ), 0 < ε ∧ closedBall z ε ⊆ interior (S i) := by
    obtain ⟨z, ε, hε, hsub⟩ := hb i
    exact ⟨z, ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
  choose z ε hε hsub using hb'
  let cap (i : I) := closedBall (z i) (ε i)
  refine ⟨cap, ?_, fun i => ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩, hsub⟩
  · intro i j hij
    have hn : (label i).val ≠ (label j).val := fun h => hij (label.injective (Subtype.ext h))
    exact (strictChamber_closure_disjoint p q r hr hn).mono
      ((hsub i).trans interior_subset) ((hsub j).trans interior_subset)
  · exact ⟨z i, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (hε i))⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualCapPlacement
