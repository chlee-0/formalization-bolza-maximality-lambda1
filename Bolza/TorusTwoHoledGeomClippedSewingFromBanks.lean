/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedBaseReadout
public import Bolza.TorusTwoHoledGeomClippedNumberedContacts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedSewingFromBanks

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedCollars
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusSideHandleClosedLabels
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open TorusTwoHoledGeomClippedLeafParameters TorusTwoHoledGeomClippedNumberedContacts
open TorusTwoHoledGeomClippedBaseReadout TorusTwoHoledGeomNumberedAffineFan
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ} {k : Fin C.core.count}

/-- The vertex-angle supplier uses the same canonical corner numbering
and the signed bank cycles of the edge supplier. -/
def ClippedVertexAngles (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (B : NumberedBanks (numberedLeafMap S E)) : Prop :=
  ∀ a : Fin (Nat.card (VertexLabel (numberedLeafMap S E))),
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => corner (numberedLeafMap S E) p.1 p.2 = a), (S.patch (E p.1).val).angle p.2) =
      if a ∈ Finset.univ.image
        (fun p : Σ i : Fin (boundaryCount C.core.incident k), Fin ((B.cycle i).length + 1) =>
          (B.cycle p.1).vertex p.2) then Real.pi else 2 * Real.pi

def clipped_sewing_of_numbered_banks (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (B : NumberedBanks (numberedLeafMap S E)) (hAngle : ClippedVertexAngles S E B) :
    ClippedSewing S E where
  injective := numbered_leaf_injective S E
  openSlotContact := numbered_open_slot_contact S E (original_slot_sewing S)
  vertexAvoidance := numbered_vertex_avoids_open_edge S E (original_slot_sewing S)
  banks := B
  vertexAngle := hAngle

/-- The remaining inputs for the chosen clipped mesh are the numbered
bank cycles and slot counts, and the vertex stars on that numbering. -/
def TwoCuffBanksAndAngles : Prop :=
  ∀ (X : GenusTwo) (c : Fin 2 → SimpleGeodesic X.val)
    (hd : Pairwise fun i j => Disjoint (range (c i).path) (range (c j).path)),
    let A := (exists_collars c hd).some
    ∃ (o : ℍ) (C : CompatibleCore A) (M : MarkedClipping c o) (d : ℕ)
      (S : ClippedFaceSelection C M d), ∀ k, ∃ (f : ℕ) (E : Fin f ≃ SideLeaf S k)
        (B : NumberedBanks (numberedLeafMap S E)), ClippedVertexAngles S E B

theorem twoCuffClippedSewing_of_banks_and_angles (h : TwoCuffBanksAndAngles) :
    TwoCuffClippedSewing := by
  intro X c hd
  obtain ⟨o, C, M, d, S, hS⟩ := h X c hd
  refine ⟨o, C, M, d, S, fun k => ?_⟩
  obtain ⟨f, E, B, hAngle⟩ := hS k
  exact ⟨f, E, ⟨clipped_sewing_of_numbered_banks S E B hAngle⟩⟩

end Bolza.TorusTwoHoledGeomClippedSewingFromBanks
