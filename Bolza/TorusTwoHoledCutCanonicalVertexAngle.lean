/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCoherentMeshAngles
public import Bolza.TorusTwoHoledCutCoherentPresentation
public import Bolza.TorusTwoHoledCutNumberedLeafReadout
public import Bolza.TorusTwoHoledCutNumberedInteriorCount
public import Bolza.TorusTwoHoledGeomNumberedAffineFan

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCanonicalVertexAngle

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshExistCoherentMeshAngles
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutCoherentPresentation TorusTwoHoledCutNumberedLeafReadout
open TorusTwoHoledCutNumberedInteriorCount TorusTwoHoledGeomNumberedAffineFan
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {P : MarkedClipping c o} {d m : ℕ}
variable {L : ClosedFaces C P d} {k : Fin C.core.count}

/-- The checked indexed corner sum on the canonical affine mesh.
The native patches and the boundary labels are those of the same
numbered closed leaf family. -/
theorem canonical_vertexAngle (H : Coherence L) (E : Fin m ≃ SideFace L k)
    (B : NumberedBanks (numberedFaceMap E))
    (hss : ∀ p r, (openSlot (numberedFaceMap E) p ∩ openSlot (numberedFaceMap E) r).Nonempty →
      openSlot (numberedFaceMap E) p = openSlot (numberedFaceMap E) r)
    (hve : ∀ a b, vertexPoint (numberedFaceMap E) a ∉ edgeMap (numberedFaceMap E) b '' positiveWeights)
    (a : Fin (Nat.card (VertexLabel (numberedFaceMap E)))) :
    (∑ p ∈ (Finset.univ : Finset (Fin m × Fin 3)).filter
        (fun p => corner (numberedFaceMap E) p.1 p.2 = a), (L.patch (E p.1).val).angle p.2) =
      if a ∈ Finset.univ.image
        (fun p : Σ i : Fin (boundaryCount C.core.incident k), Fin ((B.cycle i).length + 1) =>
          (B.cycle p.1).vertex p.2) then Real.pi else 2 * Real.pi := by
  let G := numberedFaceMap E
  let patch (j : Fin m) := L.patch (E j).val
  let h (j : Fin m) := sideMap_affine_compression H (E j)
  let hi (j : Fin m) := sideMap_injective (E j)
  let hc := closed_side_cover L k E
  let hf := open_faces_disjoint H k E
  let mesh := numberedMeshOfAffineFaces G patch h hi hc hf hss B
  let simplex := numberedSimplexOfAffineFaces G patch h hi hc hf hss hve B
  exact coherent_mesh_vertexAngle_of_upstream H (exists_polygon_presentation H) E mesh simplex
    (fun _ => rfl) B.cuffLabel B.cycleTrace a

end Bolza.TorusTwoHoledCutCanonicalVertexAngle
