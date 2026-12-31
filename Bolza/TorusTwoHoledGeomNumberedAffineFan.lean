/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomNumberedFaceStrata
public import Bolza.TorusTwoHoledCutFaceTracedFan
public import Bolza.TorusSideHandleFanCorners
public import Bolza.TorusSideHandlePrimalConnected
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
import Bolza.TorusTwoHoledCutClippedCellCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomNumberedAffineFan

open Set Topology MeasureTheory PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedSimplexData
open TorusTwoHoledCutFaceTracedFan TorusTwoHoledCutClippedCellCoverage
open TorusTwoHoledCutNativeFanCoverage
open TorusSideHandleClosedLabels TorusSideHandleClosedIncidence TorusSideHandleIndexedConnectivity
open TorusSideHandlePrimalConnected TorusSideHandleFanCorners
open TorusSideHandleAffineCompression TorusSideHandleAffinePatchTrace
open TorusTwoHoledGeomNumberedFaceStrata TorusTwoHoledGeomAffineFaceStrata
open scoped BigOperators

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count} {f : ℕ}

/-- Boundary labels are precisely the edges of the signed bank cycles. -/
def cycleEdgeLabels (G : Fin f → C(FaceDomain, D.piece k))
    (cycle : Fin (boundaryCount D.incident k) → BoundaryCycle (ends G)) :
    Finset (Fin (Nat.card (EdgeLabel G))) := by
  classical
  exact Finset.univ.filter (fun a => ∃ i j, (cycle i).edge j = a)

/-- The remaining boundary data on the numbered open edge images. -/
structure NumberedBanks (G : Fin f → C(FaceDomain, D.piece k)) where
  cuffLabel : Fin (boundaryCount D.incident k) ≃ {q : Fin n × Bool // D.incident q = k}
  cycle : Fin (boundaryCount D.incident k) → BoundaryCycle (ends G)
  cycleVertices : Pairwise fun i j => Disjoint (range (cycle i).vertex) (range (cycle j).vertex)
  cycleEdges : Pairwise fun i j => Disjoint (range (cycle i).edge) (range (cycle j).edge)
  cycleTrace : ∀ i, (⋃ j : Fin ((cycle i).length + 1),
    range (fun t : EdgeDomain => (edgeMap G ((cycle i).edge j) t).val)) = bank A (cuffLabel i).val
  slotCount : ∀ a, (edgeSlots (faceEdge G) a).card =
    if a ∈ cycleEdgeLabels G cycle then 1 else 2

/-- Derive the attaching maps and graph connectivity from the affine
face data and the contacts on the numbered edge images. -/
def numberedMeshOfAffineFaces (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (h : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hi : ∀ q, Function.Injective (G q)) (hcover : (⋃ q, range (G q)) = univ)
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (B : NumberedBanks G) :
    SurfaceMesh (Nat.card (VertexLabel G)) (Nat.card (EdgeLabel G)) f (boundaryCount D.incident k) := by
  have hd : (dual (faceEdge G)).Connected :=
    indexed_dual_connected G hcover (fun q t ht => affine_face_mem_interior (P q) (G q) (h q) ht)
      hff (affine_faces_avoid_closed_slots G P h hi hff) hss
  exact {
    ends := ends G
    corner := corner G
    faceEdge := faceEdge G
    faceJoins := faceJoins G hi
    boundaryEdges := cycleEdgeLabels G B.cycle
    slotCount := B.slotCount
    cycle := B.cycle
    cycleVertices := B.cycleVertices
    cycleEdges := B.cycleEdges
    boundaryCover := by
      intro a
      unfold cycleEdgeLabels
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
    primalConnected := labelled_primal_connected G hi hd
    dualConnected := hd }

/-- The edge and face fibres come from the same injective numbered
maps. The affine formula is kept through the resulting simplex data. -/
def numberedSimplexOfAffineFaces (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (h : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hi : ∀ q, Function.Injective (G q)) (hcover : (⋃ q, range (G q)) = univ)
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (hve : ∀ a b, vertexPoint G a ∉ edgeMap G b '' positiveWeights) (B : NumberedBanks G) :
    SimplexData (Y := D.piece k) (numberedMeshOfAffineFaces G P h hi hcover hff hss B) where
  vertexPoint := vertexPoint G
  edgeMap := edgeMap G
  faceMap := G
  edgeCorner := edgeCorner G
  edgeEnds := fun _ => rfl
  edgeVertex := edgeVertex G
  faceVertex := fun q i => (vertexPoint_corner G q i).symm
  edgeParameter := edgeParameter G hi
  faceSide := faceSide G hi
  edgeFibre := fun a _ _ _ he => edgeMap_injective G hi a he
  faceFibre := fun q _ _ _ he => hi q he
  disjointOpen := numbered_face_strata_disjoint G hff (affine_faces_avoid_closed_slots G P h hi hff) hss hve
  coverClosed := hcover

/-- Build the affine fan on the numbered leaves from pointwise face
compression, their native coverage, and the local edge and star data. -/
theorem exists_affine_fan_of_numbered_faces (G : Fin f → C(FaceDomain, D.piece k))
    (P : Fin f → TrianglePatch X) (h : ∀ q, AffineFaceCompression D k (P q) (G q))
    (hi : ∀ q, Function.Injective (G q))
    (hcover : ∀ᵐ x ∂(PaperSkeleton.Model.volume X), x ∈ D.side k → x ∈ ⋃ q, (P q).face)
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (hve : ∀ a b, vertexPoint G a ∉ edgeMap G b '' positiveWeights)
    (B : NumberedBanks G)
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hangle : ∀ a : Fin (Nat.card (VertexLabel G)),
      (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter
        (fun p => corner G p.1 p.2 = a), (P p.1).angle p.2) =
        if a ∈ Finset.univ.image
          (fun p : Σ i : Fin (boundaryCount D.incident k), Fin ((B.cycle i).length + 1) =>
            (B.cycle p.1).vertex p.2) then Real.pi else 2 * Real.pi) :
    ∃ F : FaceTracedFan D k, AffineFanCompression F := by
  have htrace (q : Fin f) := patchTrace_of_affine_compression (P q) (G q) (h q)
  let hc := closed_cover_of_native_faces G P htrace hcover
  exact ⟨{
    v := Nat.card (VertexLabel G)
    e := Nat.card (EdgeLabel G)
    f := f
    mesh := numberedMeshOfAffineFaces G P h hi hc hff hss B
    simplex := numberedSimplexOfAffineFaces G P h hi hc hff hss hve B
    cuffLabel := B.cuffLabel
    cuffTrace := B.cycleTrace
    patch := P
    patchTrace := htrace
    vertexAngle := hangle }, h⟩

end Bolza.TorusTwoHoledGeomNumberedAffineFan
