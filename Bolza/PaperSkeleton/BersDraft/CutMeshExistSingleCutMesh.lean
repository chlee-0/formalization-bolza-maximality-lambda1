/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
public import Bolza.TorusSideHandleFanCorners
import Bolza.TorusSideHandleBankLocalCuff
import Bolza.TorusSideHandleNativeSlotImage
import Bolza.TorusSideHandleRootRadialContact
import Bolza.TorusSideHandleRootSides
import Bolza.TorusSideHandleRootVertexContact
import Bolza.TorusTwoHoledCutCoherentContacts
import Bolza.TorusTwoHoledCutCanonicalVertexAngle
import Bolza.TorusTwoHoledCutIndexedCollars
import Bolza.TorusTwoHoledCutNumberedBanks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutMesh

open Set MeasureTheory Model Geodesics
open TorusSideHandleFanCorners TorusSideHandleBankLocalCuff TorusSideHandleNativeSlotImage
open TorusSideHandleRootRadialContact TorusSideHandleRootSides TorusSideHandleRootVertexContact
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutIndexedCollars
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutIndexedFanRealization TorusTwoHoledCutFaceTracedFan TorusTwoHoledCutNativeFanRealization
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutCanonicalVertexAngle TorusTwoHoledCutCoherentContacts
open TorusTwoHoledCutCoarseSideTransport TorusTwoHoledCutNumberedLeafReadout
open TorusTwoHoledCutNumberedInteriorCount TorusTwoHoledCutNumberedBanks TorusTwoHoledCutBankSegment
open TorusTwoHoledGeomNumberedAffineFan

/-- One common-depth clipped fan for every piece of the same single-cuff
cut, retaining the affine formula on each numbered face. -/
theorem exists_singleCut_affineFans (S : GenusTwo) (ξ : SimpleGeodesic S.val) :
    ∃ (A : Collars (fun _ : Fin 1 => ξ)) (D : Core A),
      ∀ k, ∃ F : FaceTracedFan D k, AffineFanCompression F := by
  let c : Fin 1 → SimpleGeodesic S.val := fun _ => ξ
  have hd : Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) :=
    fun _ _ hij => (hij (Subsingleton.elim _ _)).elim
  obtain ⟨A⟩ := exists_collars c hd
  obtain ⟨C⟩ := exists_compatible_core A
  have hcount : (1 : ℕ) ≤ 3 := Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
  obtain ⟨P⟩ := exists_marked_clipping hcount c UpperHalfPlane.I
  obtain ⟨d, L, H⟩ := exists_coherent_faces C P
  have half : NativeBankHalf A := by
    intro q x y w hne hw hproj
    exact exists_indexed_native_bank_half A q hne hw hproj
  have radial : RadialContact P := by
    constructor
    · intro p r a u v ha hu hv he
      exact radial_contact_not_frontier P (q := p) (r := r) ha hu hv he
    · intro p r a b u v ha hb hu hv hvr he
      exact radial_contact_eq_ends P (q := p) (r := r) ha hb hu hv hvr he
  have transport := coarse_side_transport_of_upstream P radial
  refine ⟨A, C.core, fun k => ?_⟩
  letI finiteLeaves : Finite (RefinedFace P d) := refinedFace_finite P d
  let E := (Finite.equivFin (SideFace L k)).symm
  let hss := coherent_openSlot_contact_of_upstream H E nativeSlot_image_positiveWeights
    transport (leaf_open_boundary_side P)
  let hv := coherent_corner_avoids_openSlot_of_upstream H E nativeSlot_image_positiveWeights
    transport (leaf_open_boundary_side P) (root_vertex_avoids_projected_open_side P)
  let G := numberedFaceMap E
  let hve := numbered_vertex_avoids_edges G hv
  obtain ⟨B⟩ := exists_numbered_banks_of_upstream H E hv hss half
  let patch (q : Fin (Nat.card (SideFace L k))) := L.patch (E q).val
  let ha (q : Fin (Nat.card (SideFace L k))) := sideMap_affine_compression H (E q)
  let hi (q : Fin (Nat.card (SideFace L k))) := sideMap_injective (E q)
  let hf := open_faces_disjoint H k E
  refine exists_affine_fan_of_numbered_faces G patch ha hi ?_ hss hve B hf
    (canonical_vertexAngle H E B hss hve)
  filter_upwards [side_patch_cover L k E] with x hx using hx.mp

/-- The compact CW realization of the same clipped single-cuff fans. -/
theorem singleCutMeshData : SingleCutMeshData := by
  intro S ξ
  obtain ⟨A, D, hD⟩ := exists_singleCut_affineFans S ξ
  refine ⟨A, D, fun k => ?_⟩
  obtain ⟨fan, _⟩ := hD k
  exact ⟨toRealizedPiece (toPieceFan (toNativeFan fan))⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSingleCutMesh
