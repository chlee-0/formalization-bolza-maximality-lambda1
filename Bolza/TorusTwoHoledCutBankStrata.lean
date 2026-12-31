/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoherentCoverage
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankStrata

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutMeshEqualityPantsSimplexSides CutMeshEqualityPantsEdgeInterval
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutCoherentCoverage
open TorusTwoHoledCutSimplexLabels
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}
variable {F : ClosedFaces C P d} {k : Fin C.core.count} {m : ℕ}

/-- On an incident bank, the actual numbered simplex images cover
with vertices and open edges alone. -/
theorem bank_covered_by_vertices_edges (H : Coherence F) (E : Fin m ≃ SideFace F k)
    (N : Numbering (fun j => sideMap F k (E j))) (q : Fin n × Bool)
    (hq : C.core.incident q = k) :
    bank A q ⊆ (range fun a => (vertexPoint N a).val) ∪
      ⋃ a, (Subtype.val : C.core.piece k → X.carrier) '' (edgeMap N a '' positiveWeights) := by
  intro x hx
  have hb : x ∈ C.core.piece k \ interior (C.core.piece k) := by
    rw [C.core.pieceBoundary k]
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hx⟩
  let y : C.core.piece k := ⟨x, hb.1⟩
  have hy : y ∈ ⋃ j, range (sideMap F k (E j)) := by
    rw [closed_side_cover F k E]
    exact mem_univ y
  obtain ⟨j, t, ht⟩ := mem_iUnion.mp hy
  have ht' : (sideMap F k (E j) t).val = x := congrArg Subtype.val ht
  rcases face_positive_or_side t with hp | ⟨i, s, rfl⟩
  · obtain ⟨h, hh⟩ := sideMap_open_formula H k (E j) t hp
    have he := (C.core.compress k ⟨_, h⟩).property
    rw [← hh, ht'] at he
    exact (hb.2 he).elim
  · have hs : slotMap (fun j => sideMap F k (E j)) (j, i) s = y := ht
    rcases edge_positive_or_vertex s with hs' | ⟨a, rfl⟩
    · right
      refine mem_iUnion.mpr ⟨faceEdge N (j, i), y, ?_, rfl⟩
      rw [edgeMap_open_image N (j, i)]
      exact ⟨s, hs', hs⟩
    · left
      refine ⟨corner N j (sideCorner i a), ?_⟩
      change (vertexPoint N (corner N j (sideCorner i a))).val = x
      rw [corner_point N j (sideCorner i a)]
      exact congrArg Subtype.val ((slotMap_vertex (fun j => sideMap F k (E j)) (j, i) a).symm.trans hs)

end Bolza.TorusTwoHoledCutBankStrata
