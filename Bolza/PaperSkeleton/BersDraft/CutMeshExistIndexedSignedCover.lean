/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedDevelopedGraph

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedCover

open Set Filter Topology Metric Model Geodesics
open CutTopologyCellRegions CutMeshEqualityPantsNativeRefinement CutMeshExistDeckGraphLocality
open CutMeshExistIndexedSignedLift CutMeshExistIndexedDevelopedGraph
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutClosedPolygon TorusTwoHoledCutCompressionFormula
open ThinPartTriangleSquare ThinPartJunctionStars
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {A : Collars c}
variable {F : Compression A}

/-- Every point of the actual closed indexed bank lift is read on a
developed closed leaf. At the cuff this follows by continuity and
local finiteness from the strict points of the same bank. -/
theorem exists_indexedGraph_at_signed (P : MarkedClipping c o) (d : ℕ)
    (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b) :
    ∃ (q : RefinedFace P d) (g : X.group), (z.val, indexedSignedChart A b z) ∈ indexedGraph G q g := by
  letI finiteLeaves := refinedFace_finite P d
  obtain ⟨ε, hε, hnear⟩ := star_neighborhood X.group X.disjoint o z.val
  let J := {j : RefinedFace P d × X.group | j.2 ∈ star X.group o z.val}
  have hJ : J.Finite :=
    ((Set.finite_univ : (univ : Set (RefinedFace P d)).Finite).prod (star_finite X.group X.disjoint o z.val)).subset
      (fun _ hj => ⟨mem_univ _, hj⟩)
  let E := ⋃ j ∈ J, indexedGraph G j.1 j.2
  have hE : IsClosed E := hJ.isClosed_biUnion fun j _ =>
    (developedGraph_compact (triangle_compact j.1.2.val.x j.1.2.val.y j.1.2.val.z)
      (indexedLeafMap_continuous G j.1) j.2).isClosed
  let H (u : indexedSignedDomain A b) := (u.val, indexedSignedChart A b u)
  have hH : Continuous H := continuous_subtypeVal.prodMk (indexedSignedChart_continuous A b)
  have hz : H z ∈ E := by
    by_contra hn
    have hW : H ⁻¹' Eᶜ ∩ {u : indexedSignedDomain A b | u.val ∈ ball z.val ε} ∈ 𝓝 z :=
      inter_mem ((hE.isOpen_compl.preimage hH).mem_nhds hn)
        ((isOpen_ball.preimage continuous_subtypeVal).mem_nhds (mem_ball_self hε))
    obtain ⟨u, ⟨hU, hb⟩, hu⟩ := (mem_closure_iff_nhds.mp (indexed_strict_signed_dense A b z)) _ hW
    obtain ⟨q, g, hgraph⟩ := exists_indexedGraph_at_strict P d G b u hu
    obtain ⟨w, hw⟩ := hgraph
    have ht : u.val ∈ translatedCell X.group o g := ⟨w.val, indexedLeaf_in_cell P q w.property, congrArg Prod.fst hw⟩
    have hj : (q, g) ∈ J := hnear u.val hb g ht
    exact hU (mem_iUnion₂.mpr ⟨(q, g), hj, ⟨w, hw⟩⟩)
  obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp hz
  exact ⟨j.1, j.2, hj⟩

/-- The actual developed closed leaves through the specified signed cut
point cover a relative native ball on that bank, for any cuff count. -/
theorem exists_indexedSigned_developed_cover (P : MarkedClipping c o) (d : ℕ)
    (G : ∀ R : regions P.axes o, ClosedPolygon F P R)
    (b : Fin n × Bool) (z : indexedSignedDomain A b) :
    ∃ r > 0, ∀ u : indexedSignedDomain A b, u.val ∈ ball z.val r →
      ∃ (q : RefinedFace P d) (g : X.group),
        (z.val, indexedSignedChart A b z) ∈ indexedGraph G q g ∧
        (u.val, indexedSignedChart A b u) ∈ indexedGraph G q g := by
  letI finiteLeaves := refinedFace_finite P d
  obtain ⟨r, hr, hnear⟩ := exists_developedGraph_along_chart X.disjoint o
    (fun q : RefinedFace P d => q.2.val.region) (indexedLeafMap G)
    (fun q => triangle_compact q.2.val.x q.2.val.y q.2.val.z) (indexedLeaf_in_cell P)
    (indexedLeafMap_continuous G) (indexedSignedChart A b) (indexedSignedChart_continuous A b) z
  refine ⟨r, hr, fun u hu => ?_⟩
  obtain ⟨q, g, hg⟩ := exists_indexedGraph_at_signed P d G b u
  exact ⟨q, g, hnear u hu q g hg, hg⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistIndexedSignedCover
