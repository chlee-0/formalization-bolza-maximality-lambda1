/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCharacteristic
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinementBoundary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels

open Set Topology Convexity Model Geodesics
open CutMeshClosedFan CutMeshCellRealization CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedCharacteristic
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

def nativeCorner (T : NativeTriangle) : Fin 3 → ℍ := ![T.x, T.y, T.z]

theorem native_edge_exists_slot (T : NativeTriangle) {a b : ℍ} (h : s(a,b) ∈ triangleEdges T) :
    ∃ i : Fin 3, s(nativeCorner T i, nativeCorner T (i + 1)) = s(a,b) := by
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

def refinedCornerImage (s : RefinedFace P k n) (i : Fin 3) : X.carrier :=
  (refinedSimplexMap s (StdSimplex.single i)).val

theorem refinedCornerImage_eq (s : RefinedFace P k n) (i : Fin 3)
    (u : faceDomain P s.1.val) (h : nativeCorner s.2.val i = u.val) :
    refinedCornerImage s i = closedFaceMap P s.1.val u := by
  change closedFaceMap P s.1.val (parentPoint s (refinedSimplexChart s (StdSimplex.single i))) = _
  have he : parentPoint s (refinedSimplexChart s (StdSimplex.single i)) = u :=
    Subtype.ext ((refinedSimplexChart_corner s i).trans h)
  rw [he]

def refinedClosedEdgeImage (s : RefinedFace P k n) (i : Fin 3) : Set X.carrier :=
  closedFaceMap P s.1.val ''
    (Subtype.val ⁻¹' spoke (nativeCorner s.2.val i) (nativeCorner s.2.val (i + 1)))

def refinedOpenEdgeImage (s : RefinedFace P k n) (i : Fin 3) : Set X.carrier :=
  closedFaceMap P s.1.val ''
    (Subtype.val ⁻¹' openSpoke (nativeCorner s.2.val i) (nativeCorner s.2.val (i + 1)))

/-- Vertex labels are cut points. Edge labels are open traces in the cut.
The definition leaves the slot counts and the attaching maps to incidence. -/
def refinedVertexLabels (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    Set X.carrier :=
  range (fun p : RefinedFace P k n × Fin 3 => refinedCornerImage p.1 p.2)

def refinedEdgeLabels (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    Set (Set X.carrier) :=
  range (fun p : RefinedFace P k n × Fin 3 => refinedOpenEdgeImage p.1 p.2)

theorem refinedVertexLabels_finite (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    (refinedVertexLabels P k n).Finite := by
  letI facesFinite := refinedFace_finite P k n
  exact finite_range _

theorem refinedEdgeLabels_finite (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    (refinedEdgeLabels P k n).Finite := by
  letI facesFinite := refinedFace_finite P k n
  exact finite_range _

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels
