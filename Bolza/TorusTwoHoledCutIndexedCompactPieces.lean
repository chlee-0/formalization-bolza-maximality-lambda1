/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedCompactPieces

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyTruncation (signedRadius)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutIndexedSides

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- Truncate the actual open component using the same signed collars. -/
def piece (A : Collars c) (k : SideIndex A) := side A k ∩ truncatedCore A

theorem piece_union (A : Collars c) : (⋃ k, piece A k) = truncatedCore A := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact hk.2
  · intro hx
    have hz := core_subset_clearAt_zero A hx
    rw [← side_union A] at hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨k, hk, hx⟩

theorem piece_disjoint (A : Collars c) :
    Pairwise (fun k j : SideIndex A => Disjoint (piece A k) (piece A j)) :=
  fun _ _ h => (side_disjoint A h).mono inter_subset_left inter_subset_left

theorem piece_compact (A : Collars c) (k : SideIndex A) : IsCompact (piece A k) := by
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro x hx
  have hc : x ∈ truncatedCore A :=
    (closure_minimal inter_subset_right (core_closed A)) hx
  have hs : x ∈ closure (side A k) := closure_mono inter_subset_left hx
  exact ⟨side_closed_in_clear A k ⟨hs, core_subset_clearAt_zero A hc⟩, hc⟩

theorem piece_interior (A : Collars c) (k : SideIndex A) :
    interior (piece A k) = side A k ∩ clearAt A 1 := by
  rw [piece, interior_inter, (side_open A k).interior_eq, clearAt_one]

theorem piece_boundary (A : Collars c) (k : SideIndex A) :
    piece A k \ interior (piece A k) =
      ⋃ q : {q : Fin n × Bool // owner A q = k}, bank A q.val := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hn⟩
    have hf : x ∈ frontier (truncatedCore A) := by
      refine ⟨subset_closure hx.2, fun hc => hn ?_⟩
      rw [piece_interior, clearAt_one]
      exact ⟨hx.1, hc⟩
    rw [core_frontier] at hf
    obtain ⟨q, hq⟩ := mem_iUnion.mp hf
    have he : owner A q = k := by
      by_contra hne
      exact Set.disjoint_left.mp (side_disjoint A hne) (bank_mem_side A q hq) hx.1
    exact mem_iUnion.mpr ⟨⟨q, he⟩, hq⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have hf : x ∈ frontier (truncatedCore A) := by
      rw [core_frontier]
      exact mem_iUnion.mpr ⟨q.val, hq⟩
    have howner : owner A q.val = k := q.property
    have hs := bank_mem_side A q.val hq
    rw [howner] at hs
    exact ⟨⟨hs, bank_subset_core A q.val hq⟩,
      fun hi => hf.2 (interior_mono inter_subset_right hi)⟩

/-- Each point on a bank is approached within the interior of its own
piece along the signed half-tube beyond the truncation. -/
theorem piece_subset_closure_interior (A : Collars c) (k : SideIndex A) :
    piece A k ⊆ closure (interior (piece A k)) := by
  intro x hx
  by_cases hi : x ∈ interior (piece A k)
  · exact subset_closure hi
  · have hb : x ∈ piece A k \ interior (piece A k) := ⟨hx, hi⟩
    rw [piece_boundary] at hb
    obtain ⟨q, hq⟩ := mem_iUnion.mp hb
    obtain ⟨θ, rfl⟩ := hq
    refine closure_mono ?_ (bank_mem_inner_half_closure A q.val θ)
    rintro _ ⟨p, rfl⟩
    rw [piece_interior]
    let r : Ioo (0 : ℝ) 2 := ⟨p.1.val, zero_lt_one.trans p.1.property.1, p.1.property.2⟩
    have he : halfMap A zero_le_one q.val p = halfMap A le_rfl q.val (r, p.2) := rfl
    refine ⟨?_, (halfMap_mem_clearAt A zero_le_one q.val p).mpr p.1.property.1⟩
    rw [he]
    have howner : owner A q.val = k := q.property
    have hp := halfMap_mem_side A q.val (r, p.2)
    rw [howner] at hp
    exact hp

end Bolza.TorusTwoHoledCutIndexedCompactPieces
