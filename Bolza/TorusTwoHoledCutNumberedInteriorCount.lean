/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedLeafReadout
public import Bolza.TorusTwoHoledCutCoherentCoverage
public import Bolza.TorusSideHandleInteriorSlotCount
import Bolza.TorusSideHandleActualCoreReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutNumberedInteriorCount

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization PaperSkeleton.BersDraft.CutMeshBase
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutNumberedLeafReadout
open TorusSideHandleActualCoreReadout TorusSideHandleInteriorSlotCount
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count} {m : ℕ}

abbrev numberedFaceMap (E : Fin m ≃ SideFace L k) (j : Fin m) := sideMap L k (E j)

/-- An interior edge of the actual closed leaf family has two slots.
The development uses the same patch and inverse collar readout for
every face and the existing checked interior-cover argument. -/
theorem actual_interior_slot_count (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (hvertex : ∀ p r, cornerPoint (numberedFaceMap E) p ∉ openSlot (numberedFaceMap E) r)
    (hss : ∀ p r, (openSlot (numberedFaceMap E) p ∩ openSlot (numberedFaceMap E) r).Nonempty →
      openSlot (numberedFaceMap E) p = openSlot (numberedFaceMap E) r)
    (a : Fin (Nat.card (EdgeLabel (numberedFaceMap E)))) {t : EdgeDomain} (ht : t ∈ positiveWeights)
    (hi : (edgeMap (numberedFaceMap E) a t).val ∈ interior (C.core.piece k)) :
    Nat.card (↥(edgeSlots (faceEdge (numberedFaceMap E)) a)) = 2 := by
  obtain ⟨F, hF⟩ := exists_actual_core_readout C k
  exact indexed_interior_slot_count (numberedFaceMap E) (fun j => sideMap_injective (E j))
    (fun j => L.patch (E j).val) F hF (fun j => sideMap_affine_compression H (E j))
    (closed_side_cover L k E) (open_faces_disjoint H k E) hvertex
    (open_face_avoids_closed_slot H k E) hss a ht hi

end Bolza.TorusTwoHoledCutNumberedInteriorCount
