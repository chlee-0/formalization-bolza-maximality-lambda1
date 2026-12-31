/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedBankReadout
public import Bolza.TorusTwoHoledGeomClippedSewingFromBanks
public import Bolza.TorusTwoHoledCutNumberedBanks
import Bolza.PaperSkeleton.BersDraft.CutMeshExistClippedMeshAngles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedBankAngles

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutNumberedInteriorCount TorusTwoHoledCutNumberedBanks TorusTwoHoledCutBankSegment
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open TorusTwoHoledGeomClippedNumberedContacts TorusTwoHoledGeomClippedBaseReadout
open TorusTwoHoledGeomClippedSewingFromBanks TorusTwoHoledGeomNumberedAffineFan
open TorusTwoHoledGeomClippedBankReadout
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ} {k : Fin C.core.count}

private theorem corner_avoids_slot (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (p r : Fin f × Fin 3) :
    cornerPoint (numberedLeafMap S E) p ∉ openSlot (numberedLeafMap S E) r := by
  let G := numberedLeafMap S E
  change G p.1 (Convexity.StdSimplex.single p.2) ∉ openSlot G (r.1, r.2)
  rw [← vertexPoint_corner G p.1 p.2, ← openSlot_faceEdge G r.1 r.2]
  exact numbered_vertex_avoids_open_edge S E (original_slot_sewing S)
    (corner G p.1 p.2) (faceEdge G r.1 r.2)

/-- Use the signed cycles and slot counts on the very same numbering as
the clipped corner-star theorem. -/
theorem exists_clipped_banks_and_angles_of_upstream (S : ClippedFaceSelection C M d)
    (E : Fin f ≃ SideLeaf S k) (hHalf : NativeBankHalf A) :
    ∃ B : NumberedBanks (numberedLeafMap S E), ClippedVertexAngles S E B := by
  have hReadout := numbered_bank_readout_eq S E
  have hContact := numbered_open_slot_contact S E (original_slot_sewing S)
  have hBanks := exists_numbered_banks_of_upstream (bankClosedFaces_coherent S) E
    (by simpa only [hReadout] using corner_avoids_slot S E)
    (by simpa only [hReadout] using hContact) hHalf
  rw [hReadout] at hBanks
  obtain ⟨banks⟩ := hBanks
  exact ⟨banks, PaperSkeleton.BersDraft.CutMeshExistClippedMeshAngles.clipped_mesh_vertexAngle
    S E banks hContact (numbered_vertex_avoids_open_edge S E (original_slot_sewing S))⟩

end Bolza.TorusTwoHoledGeomClippedBankAngles
