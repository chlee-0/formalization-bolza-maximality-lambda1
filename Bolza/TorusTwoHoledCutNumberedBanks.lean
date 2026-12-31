/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCanonicalBankCycles
public import Bolza.TorusTwoHoledCutBankSegment
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNumberedBanks

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization PaperSkeleton.BersDraft.CutMeshBase
open PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization (edgePositive_dense)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces
open TorusTwoHoledCutCanonicalBankCycles TorusTwoHoledCutNumberedInteriorCount
open TorusTwoHoledCutBankSegment TorusTwoHoledGeomNumberedAffineFan
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count} {m : ℕ}

/-- Pairwise disjoint signed cycles and their slot counts on the
canonical numbered leaves. The remaining native half-cuff theorem is
the exact side-handle upstream input. -/
theorem exists_numbered_banks_of_upstream (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (hvertex : ∀ p r, cornerPoint (numberedFaceMap E) p ∉ openSlot (numberedFaceMap E) r)
    (hss : ∀ p r, (openSlot (numberedFaceMap E) p ∩ openSlot (numberedFaceMap E) r).Nonempty →
      openSlot (numberedFaceMap E) p = openSlot (numberedFaceMap E) r)
    (half : NativeBankHalf A) :
    Nonempty (NumberedBanks (numberedFaceMap E)) := by
  classical
  obtain ⟨label, cycle, hvertices, hedges, htrace, hbank⟩ :=
    exists_canonical_bank_cycles E H hvertex hss
  let G := numberedFaceMap E
  refine ⟨⟨label, cycle, hvertices, hedges, htrace, fun a => ?_⟩⟩
  by_cases ha : a ∈ cycleEdgeLabels G cycle
  · rw [if_pos ha]
    have he : ∃ i j, (cycle i).edge j = a := by
      unfold cycleEdgeLabels at ha
      exact (Finset.mem_filter.mp ha).2
    obtain ⟨i, j, hj⟩ := he
    obtain ⟨t, ht, hb⟩ := (hbank i a).mp ⟨j, hj⟩
    have hc := actual_bank_slot_count_of_upstream H E half a ht (label i).val hb
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc
  · rw [if_neg ha]
    obtain ⟨t, ht⟩ := edgePositive_dense.nonempty
    let y := edgeMap G a t
    have hi : y.val ∈ interior (C.core.piece k) := by
      by_contra hn
      have hbd : y.val ∈ C.core.piece k \ interior (C.core.piece k) := ⟨y.property, hn⟩
      rw [C.core.pieceBoundary k] at hbd
      obtain ⟨q, hq⟩ := mem_iUnion.mp hbd
      obtain ⟨i, hi⟩ := label.surjective q
      have hq' : y.val ∈ bank A (label i).val := by rwa [hi]
      obtain ⟨j, hj⟩ := (hbank i a).mpr ⟨t, ht, hq'⟩
      apply ha
      unfold cycleEdgeLabels
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hj⟩
    have hc := actual_interior_slot_count H E hvertex hss a ht hi
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc

end Bolza.TorusTwoHoledCutNumberedBanks
