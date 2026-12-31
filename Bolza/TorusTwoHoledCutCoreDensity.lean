/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedCompactPieces

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoreDensity

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCompactPieces

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

theorem core_subset_closure_interior (A : Collars c) :
    truncatedCore A ⊆ closure (interior (truncatedCore A)) := by
  intro x hx
  rw [← piece_union A] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact closure_mono (interior_mono (by rw [← piece_union A]; exact subset_iUnion (piece A) j))
    (piece_subset_closure_interior A j hj)

/-- The partition into compact pieces inherits density of the interior from
the actual collar truncation. It therefore works with any reindexing. -/
theorem piece_subset_closure_interior (D : Core A) (k : Fin D.count) :
    D.piece k ⊆ closure (interior (D.piece k)) := by
  let U : Set X.carrier := (⋃ j : {j : Fin D.count // j ≠ k}, D.piece j.val)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j : {j : Fin D.count // j ≠ k} =>
      (D.pieceCompact j.val).isClosed).isOpen_compl
  have hInt : U ∩ interior (truncatedCore A) ⊆ interior (D.piece k) := by
    apply ((hU.inter isOpen_interior).subset_interior_iff).mpr
    rintro x ⟨hx, hxc⟩
    have hcore : x ∈ truncatedCore A := interior_subset hxc
    rw [← D.compactCover] at hcore
    obtain ⟨j, hj⟩ := mem_iUnion.mp hcore
    by_cases he : j = k
    · rwa [← he]
    · exact (hx (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)).elim
  intro x hx
  have hxU : x ∈ U := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (D.pieceDisjoint j.property) hj hx
  have hxcore : x ∈ truncatedCore A := by
    rw [← D.compactCover]
    exact mem_iUnion.mpr ⟨k, hx⟩
  apply mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨y, hy⟩ := mem_closure_iff.mp (core_subset_closure_interior A hxcore)
    (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
  exact ⟨y, hy.1.1, hInt ⟨hy.1.2, hy.2⟩⟩

end Bolza.TorusTwoHoledCutCoreDensity
