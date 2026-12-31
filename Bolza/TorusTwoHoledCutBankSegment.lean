/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNativeSlotSupport
public import Bolza.TorusTwoHoledCutPhysicalReadout
public import Bolza.TorusTwoHoledCutNumberedInteriorCount
public import Bolza.TorusSideHandleBankGerm
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.TorusSideHandleDevelopedPatchChart
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankSegment

open Set Filter Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshBase CutMeshExistSlotHalves CutMeshExistSlotHeight
open CutMeshTriangleBoundary (openSpoke)
open TorusSideHandleSlotDevelopment
open CutTopologyCuffCylinder (Radial)
open CutTopologyHalfPatches (signedValue)
open ThinPartFanTriangles ThinPartFanMeasure
open ThinPartNativeHalfspaces (coordinates)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutBankCoordinates TorusTwoHoledCutSignedExtension
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutNumberedInteriorCount
open TorusTwoHoledCutNativeSlotSupport TorusTwoHoledCutPhysicalReadout
open TorusSideHandleAffineCompression TorusSideHandleAffineSlots TorusSideHandleDevelopedPatchChart
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence TorusSideHandleIndexedSlotDevelopment
open TorusSideHandleBankReadout TorusSideHandleBankGerm
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {L : ClosedFaces C P d} {k : Fin C.core.count} {m : ℕ}

/-- The closed representative of an actual bank slot projects into
its cuff, with the literal endpoints from the numbered affine lift. -/
theorem liftedEdge_projects_into_cuff (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (a : Fin (Nat.card (EdgeLabel (numberedFaceMap E)))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (q : Fin n × Bool) (hq : (edgeMap (numberedFaceMap E) a s).val ∈ bank A q) :
    let B := liftedEdge (numberedFaceMap E) (fun j => L.patch (E j).val) a
    MapsTo X.projection (spoke (B (StdSimplex.single 0)) (B (StdSimplex.single 1)))
      (range (c q.1).path) := by
  obtain ⟨F, hF, hBank⟩ := exists_physical_readout C k
  let p := edgeRepresentative (numberedFaceMap E) a
  let S := L.patch (E p.1).val
  let B := liftedEdge (numberedFaceMap E) (fun j => L.patch (E j).val) a
  have hread : F (edgeMap (numberedFaceMap E) a s) = X.projection (B s) :=
    sideMap_readout H (E p.1) F hF (StdSimplex.map (sideCorner p.2) s)
  have hc : X.projection (B s) ∈ range (c q.1).path := by
    rw [← hread]
    exact (readout_mem_cuff_iff C.core k F hF hBank q.1 _).mpr ⟨q.2, hq⟩
  have hm (t : EdgeDomain) : B t ∈ (E p.1).val.2.val.region := by
    have ht := patchParam_mem_triangle S (StdSimplex.map (sideCorner p.2) t)
    change B t ∈ triangle S.x S.p S.q at ht
    have hv := H.vertices (E p.1).val
    change S.x = _ ∧ S.p = _ ∧ S.q = _ at hv
    rw [hv.1, hv.2.1, hv.2.2] at ht
    exact ht
  exact leaf_spoke_projects_into_cuff (E p.1).val (hm (StdSimplex.single 0))
    (hm (StdSimplex.single 1)) (hm s) (nativeSlot_openSpoke S p.2 hs) q.1 hc

/-- Exact upstream cuff germ from the side-handle local-cuff proof. -/
def NativeBankHalf (A : Collars c) : Prop :=
  ∀ (q : Fin n × Bool) {x y w : ℍ}, x ≠ y → w ∈ openSpoke x y →
    MapsTo X.projection (spoke x y) (range (c q.1).path) →
    ∃ b : Bool, ∀ᶠ u in 𝓝 w, ∀ h : X.projection u ∈ A.tube q.1,
      0 ≤ signedValue q.2 (radius A q.1 ⟨X.projection u, h⟩) →
        u ∈ closedHalf (edgeHeight x y ∘ coordinates) b

theorem actual_bank_slot_count_of_upstream (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (half : NativeBankHalf A)
    (a : Fin (Nat.card (EdgeLabel (numberedFaceMap E)))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (q : Fin n × Bool) (hq : (edgeMap (numberedFaceMap E) a s).val ∈ bank A q) :
    Nat.card (↥(edgeSlots (faceEdge (numberedFaceMap E)) a)) = 1 := by
  let G := numberedFaceMap E
  let T (j : Fin m) := L.patch (E j).val
  let B := liftedEdge G T a
  let p := edgeRepresentative G a
  obtain ⟨F, hTube, hF⟩ := exists_actual_readout_with_chart C
  have hi (j : Fin m) := sideMap_injective (E j)
  have hf (j : Fin m) := sideMap_affine_compression H (E j)
  obtain ⟨_, hopen, hdev⟩ := exists_indexed_slot_developments G hi T
    (F.comp ⟨Subtype.val, continuous_subtypeVal⟩) (hF k) hf a
  have hp := (mem_edgeSlots_iff_openSlot G a p).mpr (openSlot_edgeRepresentative G a)
  obtain ⟨S, _⟩ := hdev p hp
  have hne : B (StdSimplex.single 0) ≠ B (StdSimplex.single 1) :=
    (ThinPartTriangleDirections.determinant_vertices _ _ _
      ((S.sign_from_edge (TorusSideHandleIndexedSlotSeparation.patchCorner_nondegenerate (T p.1))).1)).1
  obtain ⟨b, hb⟩ := half q hne (hopen s hs) (liftedEdge_projects_into_cuff H E a hs q hq)
  exact indexed_bank_slot_count_of_native_half G hi T F hTube (hF k) hf
    (open_faces_disjoint H k E) a hs q hq b hb

end Bolza.TorusTwoHoledCutBankSegment
