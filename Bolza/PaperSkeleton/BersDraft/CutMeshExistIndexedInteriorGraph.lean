/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedDevelopedGraph
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedInteriorGraph

open Set Metric Topology Model Geodesics ClosedGeodesicsLoops
open CutTopologyCellRegions CutMeshEqualityPantsNativeRefinement CutMeshExistDeckGraphLocality
open CutMeshExistIndexedDevelopedGraph
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement TorusTwoHoledCutClosedPolygon
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutCompatibleCore
open ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}

/-- Different points of a developed leaf can meet the local chart only
on the same actual cut point. At an interior point the selected
leaves cover a full native ball by incidences through that point. -/
theorem exists_indexedInterior_developed_cover (C : CompatibleCore A) (P : MarkedClipping c o) (d : ℕ)
    (G : ∀ R : regions P.axes o, ClosedPolygon C.compression P R)
    (k : Fin C.core.count) (z : ℍ) (hz : X.projection z ∈ C.core.side k) :
    ∃ r > 0, ∀ u ∈ ball z r, ∃ (q : RefinedFace P d) (g : X.group),
      (z, (C.core.compress k ⟨X.projection z, hz⟩).val) ∈ indexedGraph G q g ∧
      u ∈ (g : ℍ ≃ᵢ ℍ) '' q.2.val.region := by
  letI finiteLeaves := refinedFace_finite P d
  let V := X.projection ⁻¹' C.core.side k
  let l (u : V) : C.core.side k := ⟨X.projection u.val, u.property⟩
  let H (u : V) := (C.core.compress k (l u)).val
  have hH : Continuous H := continuous_subtypeVal.comp ((C.core.compress k).continuous.comp
    (((projection_continuous X).comp continuous_subtypeVal).subtype_mk _))
  obtain ⟨ε, hε, hnear⟩ := exists_developedGraph_along_chart X.disjoint o
    (fun q : RefinedFace P d => q.2.val.region) (indexedLeafMap G)
    (fun q => triangle_compact q.2.val.x q.2.val.y q.2.val.z) (indexedLeaf_in_cell P)
    (indexedLeafMap_continuous G) H hH ⟨z, hz⟩
  have hV : IsOpen V := (C.core.sideOpen k).preimage (projection_continuous X)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV z hz
  refine ⟨min ε δ, lt_min hε hδ, fun u hu => ?_⟩
  have huV : u ∈ V := hball (ball_subset_ball (min_le_right _ _) hu)
  have hc : X.projection u ∈ clearAt A 0 := by
    rw [clearAt_zero A, ← C.core.cover]
    exact mem_iUnion.mpr ⟨k, huV⟩
  obtain ⟨q, g, hgraph⟩ := exists_indexedGraph_at_compressed P d G u hc
  have hcomp : H ⟨u, huV⟩ = (C.compression.map ⟨X.projection u, hc⟩).val :=
    C.restriction k (l ⟨u, huV⟩) hc
  have hg : (u, H ⟨u, huV⟩) ∈ indexedGraph G q g := by
    rw [hcomp]
    exact hgraph
  have hroot := hnear ⟨u, huV⟩ (ball_subset_ball (min_le_left _ _) hu) q g hg
  obtain ⟨w, hw⟩ := hg
  exact ⟨q, g, hroot, w.val, w.property, congrArg Prod.fst hw⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedInteriorGraph
