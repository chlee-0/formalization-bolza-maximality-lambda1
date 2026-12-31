/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClosedIncidence
import all Bolza.TorusSideHandleClosedContact
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleOpenEdgeIncidence

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots (side_of_open_side)
open TorusSideHandleClosedContact TorusSideHandleClosedLabels TorusSideHandleClosedIncidence

variable {Y : Type} [TopologicalSpace Y] {f : ℕ}

/-- The closed faces through an open edge point are exactly the faces
with a slot on that edge. -/
theorem mem_face_range_iff_incident_slot (G : Fin f → C(FaceDomain, Y))
    (a : Fin (Nat.card (EdgeLabel G))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (hvertex : ∀ p r, cornerPoint G p ∉ openSlot G r)
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (q : Fin f) :
    edgeMap G a s ∈ range (G q) ↔ ∃ i, (q, i) ∈ edgeSlots (faceEdge G) a := by
  let r := edgeRepresentative G a
  let z := edgeMap G a s
  have hz : z ∈ openSlot G r := ⟨s, hs, rfl⟩
  have hv : z ∉ range (cornerPoint G) := by
    rintro ⟨p, hp⟩
    exact hvertex p r (hp.symm ▸ hz)
  constructor
  · rintro ⟨t, ht⟩
    rcases face_positive_or_side t with h | ⟨i, u, rfl⟩
    · exact (disjoint_left.mp (hfs q r) ⟨t, h, ht⟩ ⟨s, rfl⟩).elim
    · have htu : slotMap G (q, i) u = z := ht
      have hu : u ∈ positiveWeights := by
        apply slot_point_positive G (q, i)
        intro hm
        apply hv
        rw [← htu]
        exact hm
      have he := hss (q, i) r ⟨z, ⟨u, hu, ht⟩, hz⟩
      exact ⟨i, (mem_edgeSlots_iff_openSlot G a (q, i)).mpr
        (he.trans (openSlot_edgeRepresentative G a))⟩
  · rintro ⟨i, hi⟩
    have he := (mem_edgeSlots_iff_openSlot G a (q, i)).mp hi
    have hm : z ∈ openSlot G (q, i) := (he.trans (openSlot_edgeRepresentative G a).symm).symm ▸ hz
    obtain ⟨u, _, hu⟩ := hm
    exact ⟨StdSimplex.map (sideCorner i) u, hu⟩

/-- For injective closed faces the incidence above counts each face
once. A single open point cannot belong to two slots of one simplex. -/
theorem incident_slot_unique_in_face (G : Fin f → C(FaceDomain, Y))
    (a : Fin (Nat.card (EdgeLabel G))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (q : Fin f) (hi : Function.Injective (G q)) {i j : Fin 3}
    (h₁ : (q, i) ∈ edgeSlots (faceEdge G) a) (h₂ : (q, j) ∈ edgeSlots (faceEdge G) a) : i = j := by
  have hfind (l : Fin 3) (hl : (q, l) ∈ edgeSlots (faceEdge G) a) :
      edgeMap G a s ∈ openSlot G (q, l) := by
    rw [(mem_edgeSlots_iff_openSlot G a (q, l)).mp hl, ← openSlot_edgeRepresentative G a]
    exact ⟨s, hs, rfl⟩
  obtain ⟨t, ht, he⟩ := hfind i h₁
  obtain ⟨u, _, hu⟩ := hfind j h₂
  exact side_of_open_side ht (hi (he.trans hu.symm))

end Bolza.TorusSideHandleOpenEdgeIncidence
