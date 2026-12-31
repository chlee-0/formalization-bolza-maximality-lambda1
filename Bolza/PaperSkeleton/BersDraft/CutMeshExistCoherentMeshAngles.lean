/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedCornerReadout
public import Bolza.TorusTwoHoledCutCoherentCoverage
public import Bolza.ThinPartNativeHalfspaces
import Bolza.TorusTwoHoledCutIndexedSimplexCW

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCoherentMeshAngles

open Set Topology Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshIncidenceCounts
open CutMeshExistIndexedCornerReadout CutTopologyCellRegions
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClosedLeaf TorusTwoHoledCutClosedPolygon
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutIndexedSimplexData TorusTwoHoledCutIndexedSimplexCW
open TorusTwoHoledCutNativeFanCoverage
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {P : MarkedClipping c o} {d : ℕ}
variable {k : Fin C.core.count} {v e f b : ℕ}

/-- The angle field on the actual coherent numbered fan. The polygon
presentation identifies the same closed face maps and preserves the native patches. -/
theorem coherent_mesh_vertexAngle_of_upstream {L : ClosedFaces C P d} (H : Coherence L)
    (hpolygon : ∃ (G : ∀ S : regions P.axes o, ClosedPolygon C.compression P S)
      (label : regions P.axes o → Fin C.core.count),
      (∀ S u, coordinates u ∈ interior S.val → X.projection u ∈ C.core.side (label S)) ∧
      ∀ q : RefinedFace P d, L.label q = label q.1.1 ∧
        ∀ t, (L.map q t).val = (G q.1.1).map (polygonPoint q t))
    (E : Fin f ≃ SideFace L k) (mesh : SurfaceMesh v e f b)
    (F : SimplexData (Y := C.core.piece k) mesh)
    (hface : ∀ q, F.faceMap q = sideMap L k (E q))
    (cuffLabel : Fin b ≃ {j : Fin n × Bool // C.core.incident j = k})
    (cuffTrace : ∀ i, (⋃ j, range (fun t : EdgeDomain => (F.edgeMap ((mesh.cycle i).edge j) t).val)) =
      bank A (cuffLabel i).val) (a : Fin v) :
    (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => mesh.corner p.1 p.2 = a), (L.patch (E p.1).val).angle p.2) =
      if a ∈ boundaryVertices mesh then Real.pi else 2 * Real.pi := by
  obtain ⟨G, label, hside, hpolygonMap⟩ := hpolygon
  let I : SideFace L k ≃ {q : RefinedFace P d // label q.1.1 = k} :=
    { toFun := fun q => ⟨q.val, (hpolygonMap q.val).1.symm.trans q.property⟩
      invFun := fun q => ⟨q.val, (hpolygonMap q.val).1.trans q.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let φ := E.trans I
  let R := realization F
  have hclosed (q : Fin f) (t : FaceDomain) :
      (R.faceMap q t).val = (G (φ q).val.1.1).map (polygonPoint (φ q).val t) := by
    change (F.faceMap q t).val = (G (E q).val.1.1).map (polygonPoint (E q).val t)
    rw [hface q]
    exact (sideMap_val L k (E q) t).trans ((hpolygonMap (E q).val).2 t)
  have hdis := native_face_disjoint (D := C.core) (k := k) F (fun q => L.patch (E q).val) (fun q => by
    rw [hface q]
    exact sideMap_trace L k (E q))
  exact indexed_vertexAngle (C := C) (P := P) (d := d) (k := k) G label hside φ R hclosed cuffLabel cuffTrace
    (fun q => L.patch (E q).val) (fun q => H.vertices (E q).val) hdis a

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCoherentMeshAngles
