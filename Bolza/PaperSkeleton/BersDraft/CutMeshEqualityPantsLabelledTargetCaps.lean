/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberCappedRange

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLabelledTargetCaps

open Set CutMeshPlanarNormalSphereCapInversion

variable {I S : Type}

/-- Assign a cap only to the chamber with its given cuff label. -/
def labelledTargetCap (L : I ↪ S) (cap : I → Set ℂ) (s : S) : Set ℂ := by
  classical
  exact if h : s ∈ range L then cap (Classical.choose h) else ∅

theorem labelledTargetCap_label (L : I ↪ S) (cap : I → Set ℂ) (i : I) :
    labelledTargetCap L cap (L i) = cap i := by
  classical
  unfold labelledTargetCap
  have h : L i ∈ range L := mem_range_self i
  rw [dif_pos h]
  exact congrArg cap (L.injective (Classical.choose_spec h))

theorem labelledTargetCap_empty (L : I ↪ S) (cap : I → Set ℂ) {s : S} (hs : s ∉ range L) :
    labelledTargetCap L cap s = ∅ := by
  classical
  unfold labelledTargetCap
  rw [dif_neg hs]

/-- The sign-indexed caps remove precisely the original labelled interiors. -/
theorem labelledTargetCap_open_union (L : I ↪ S) (cap : I → Set ℂ) :
    (⋃ s, includeComplex '' interior (labelledTargetCap L cap s)) =
      ⋃ i, includeComplex '' interior (cap i) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨s, hz⟩ := mem_iUnion.mp hz
    by_cases hs : s ∈ range L
    · obtain ⟨i, rfl⟩ := hs
      rw [labelledTargetCap_label] at hz
      exact mem_iUnion.mpr ⟨i, hz⟩
    · rw [labelledTargetCap_empty L cap hs, interior_empty, image_empty] at hz
      exact (notMem_empty z hz).elim
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨L i, ?_⟩
    rwa [labelledTargetCap_label]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLabelledTargetCaps
