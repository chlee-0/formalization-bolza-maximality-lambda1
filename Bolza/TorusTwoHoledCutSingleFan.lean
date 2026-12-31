/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutSingleNativeInputs
public import Bolza.TorusTwoHoledCutCanonicalVertexAngle
public import Bolza.TorusTwoHoledCutNumberedBanks
import Bolza.TorusTwoHoledCutCoherentCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutSingleFan

open Set Filter Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutCoherentContacts
open TorusTwoHoledCutNumberedInteriorCount TorusTwoHoledCutNumberedBanks
open TorusTwoHoledCutSingleNativeInputs TorusTwoHoledCutCanonicalVertexAngle
open TorusTwoHoledCutFaceTracedFan TorusTwoHoledGeomNumberedAffineFan TorusSideHandleFanCorners
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 1 → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {P : MarkedClipping c o} {d m : ℕ}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

/-- The numbered closed leaves of an actual one-cuff cut realize a
fan with its native affine trace on the same cells. -/
theorem exists_single_fan (H : Coherence L) (E : Fin m ≃ SideFace L k) :
    ∃ B : FaceTracedFan C.core k, AffineFanCompression B := by
  let G := numberedFaceMap E
  let patch (j : Fin m) := L.patch (E j).val
  have images := native_slot_images X
  have transport := coarse_transport P
  have boundary := leaf_boundary_side P d
  have hss := coherent_openSlot_contact_of_upstream H E images transport boundary
  have hv := coherent_corner_avoids_openSlot_of_upstream H E images transport boundary
    (coarse_vertex_avoids_side P)
  have hve := numbered_vertex_avoids_edges G hv
  obtain ⟨B⟩ := exists_numbered_banks_of_upstream H E hv hss (native_bank_half A)
  have hcover : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∈ C.core.side k →
      x ∈ ⋃ j, (patch j).face := by
    filter_upwards [side_patch_cover L k E] with x hx using hx.mp
  exact exists_affine_fan_of_numbered_faces G patch (fun j => sideMap_affine_compression H (E j))
    (fun j => sideMap_injective (E j)) hcover hss hve B
    (open_faces_disjoint H k E) (canonical_vertexAngle H E B hss hve)

end Bolza.TorusTwoHoledCutSingleFan
