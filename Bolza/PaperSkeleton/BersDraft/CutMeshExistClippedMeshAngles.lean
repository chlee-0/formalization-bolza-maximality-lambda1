/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedCornerReadout
public import Bolza.TorusTwoHoledGeomClippedFanCompletion
import Bolza.TorusTwoHoledCutIndexedSimplexCW
import Bolza.TorusTwoHoledCutInjectiveLeaves
import Bolza.TorusTwoHoledCutClippedCellCoverage
import Bolza.TorusSideHandleAffinePatchTrace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistClippedMeshAngles

open Set Topology Model Geodesics
open CutMeshCellRealization CutTopologyTriangleProjection
open CutMeshExistIndexedCornerReadout
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClosedLeaf TorusTwoHoledCutInjectiveLeaves
open TorusTwoHoledCutIndexedSimplexCW TorusTwoHoledCutClippedCellCoverage TorusTwoHoledCutNativeFanCoverage
open TorusSideHandleAffineCompression TorusSideHandleAffinePatchTrace
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedAffineFormula
open TorusTwoHoledGeomClippedFanCompletion TorusTwoHoledGeomNumberedAffineFan
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d f : ℕ}
variable {k : Fin C.core.count}

/-- The corner sums for the clipped sewing use the canonical corner
labels and the supplied signed bank cycles on those very leaves. -/
theorem clipped_mesh_vertexAngle (S : ClippedFaceSelection C M d) (E : Fin f ≃ SideLeaf S k)
    (B : NumberedBanks (numberedLeafMap S E))
    (hss : ∀ p r,
      (openSlot (numberedLeafMap S E) p ∩ openSlot (numberedLeafMap S E) r).Nonempty →
        openSlot (numberedLeafMap S E) p = openSlot (numberedLeafMap S E) r)
    (hve : ∀ a b, vertexPoint (numberedLeafMap S E) a ∉ edgeMap (numberedLeafMap S E) b '' positiveWeights)
    (a : Fin (Nat.card (VertexLabel (numberedLeafMap S E)))) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => corner (numberedLeafMap S E) p.1 p.2 = a), (S.patch (E p.1).val).angle p.2) =
      if a ∈ Finset.univ.image
        (fun p : Σ i : Fin (boundaryCount C.core.incident k), Fin ((B.cycle i).length + 1) =>
          (B.cycle p.1).vertex p.2) then Real.pi else 2 * Real.pi := by
  let G := numberedLeafMap S E
  let patch (j : Fin f) := S.patch (E j).val
  have hc (j : Fin f) : AffineFaceCompression C.core k (patch j) (G j) :=
    side_leaf_affine_compression S k (E j)
  have hi (j : Fin f) : Function.Injective (G j) :=
    simplexMap_injective C (E j).val (S.polygon (E j).val.1.1) k
      (fun u hu => (E j).property ▸ S.side (E j).val.1.1 u hu) (patch j)
      (S.ordered (E j).val).1 (S.ordered (E j).val).2.1 (S.ordered (E j).val).2.2
  have hf := numbered_clipped_open_faces_disjoint (fun j => (E j).val)
    (fun _ _ h => E.injective (Subtype.ext h)) patch G
    (fun j => (S.ordered (E j).val).1) (fun j => (S.ordered (E j).val).2.1)
    (fun j => (S.ordered (E j).val).2.2) hc
  have htrace (j : Fin f) := patchTrace_of_affine_compression (patch j) (G j) (hc j)
  let hcover := closed_cover_of_native_faces (D := C.core) (k := k) G patch htrace
    (side_leaf_patches_cover S k E)
  let T := numberedSimplexOfAffineFaces G patch hc hi hcover hf hss hve B
  let R := realization T
  have hface (j : Fin f) (t : FaceDomain) :
      (R.faceMap j t).val = (S.polygon (E j).val.1.1).map (polygonPoint (E j).val t) :=
    rfl
  exact indexed_vertexAngle (C := C) (P := M) (d := d) (k := k) S.polygon S.label S.side
    E R hface B.cuffLabel B.cycleTrace patch (fun j => S.ordered (E j).val)
    (native_face_disjoint (D := C.core) (k := k) T patch htrace) a

end Bolza.PaperSkeleton.BersDraft.CutMeshExistClippedMeshAngles
