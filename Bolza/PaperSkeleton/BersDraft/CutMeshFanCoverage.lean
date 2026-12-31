/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFanBases
public import Bolza.PaperSkeleton.BersDraft.CutMeshFanDeterminant
public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTriangleFanCoverage
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierEdgesCover

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFanCoverage

open Set Topology Model Geodesics
open CutMeshFanBases CutMeshFanDeterminant CutMeshPolygonMarks
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCellRegions CutTopologyPolygonBoundary
open CutTopologyActiveFaces CutTopologyFrontierEdgesCover CutTopologyMarkedCellRefinement
open CutTopologyNativeFanCover
open CutTopologyTriangleFanCoverage
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem frontier_eq_fanBases (P : MarkedPolygonFamily A D x) (R : regions A x) :
    frontier R.val = ⋃ i : fanBases P.marks R.val,
      segment ℝ (coordinates (baseLeft i)) (coordinates (baseRight i)) :=
  (P.frontier_eq R).trans (union_markedSegments_eq_fanBases P.marks R.val)

private theorem fanBases_nonempty (P : MarkedPolygonFamily A D x) (R : regions A x) :
    Nonempty (fanBases P.marks R.val) := by
  have hK : IsCompact R.val := by
    rw [← P.region_eq R]
    exact weakRegion_compact A x (P.center R).val
  have hv : Convex ℝ R.val := by
    rw [← P.region_eq R]
    exact weakRegion_convex A x (P.center R).val
  have hi : (interior R.val).Nonempty := by
    rw [← P.region_eq R]
    exact ⟨_, (P.center R).property.2⟩
  obtain ⟨_, hns⟩ := frontier_preconnected_not_subsingleton hK hv hi
  have hn : (frontier R.val).Nonempty := by
    by_contra h
    apply hns
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.subsingleton_empty
  obtain ⟨p, hp⟩ := hn
  rw [frontier_eq_fanBases P R] at hp
  obtain ⟨i, _⟩ := mem_iUnion.mp hp
  exact ⟨i⟩

/-- The native geodesic fan covers the whole closed marked polygon. -/
theorem native_eq_fanTriangles (P : MarkedPolygonFamily A D x) (R : regions A x) :
    coordinates ⁻¹' R.val = ⋃ i : fanBases P.marks R.val,
      triangle (P.center R).val (baseLeft i) (baseRight i) := by
  letI basesNonempty := fanBases_nonempty P R
  have hfront : frontier (weakRegion A x (P.center R).val) = ⋃ i : fanBases P.marks R.val,
      segment ℝ (coordinates (baseLeft i)) (coordinates (baseRight i)) :=
    (congrArg frontier (P.region_eq R)).trans (frontier_eq_fanBases P R)
  calc
    _ = coordinates ⁻¹' weakRegion A x (P.center R).val :=
      congrArg (fun K => coordinates ⁻¹' K) (P.region_eq R).symm
    _ = _ := weakRegion_eq_native_triangles (P.center R).property.2 baseLeft baseRight hfront

theorem fanTriangle_determinant_ne (P : MarkedPolygonFamily A D x) (R : regions A x)
    (i : fanBases P.marks R.val) : determinant (P.center R).val (baseLeft i) (baseRight i) ≠ 0 := by
  have hm := (base_spec i).2
  apply determinant_ne_of_frontier_segment (P.center R).property.1 (P.center R).property.2
  · exact fun h => hm.2.2.1 (congrArg coordinates h)
  · rw [P.region_eq R]
    exact hm.2.2.2.1

/-- The fan supplier in the finite-label form of the cut mesh design. -/
theorem exists_native_fan (P : MarkedPolygonFamily A D x) (R : regions A x) :
    ∃ (B : Finset (Sym2 ℍ)) (a b : B → ℍ),
      (∀ i, i.val = s(a i, b i)) ∧
      (∀ i, (coordinates (a i), coordinates (b i)) ∈
        markedSegments (coordinates '' P.marks) R.val) ∧
      (∀ i, determinant (P.center R).val (a i) (b i) ≠ 0) ∧
      coordinates ⁻¹' R.val = ⋃ i, triangle (P.center R).val (a i) (b i) := by
  let hB := fanBases_finite P.marksFinite R.val
  let e : hB.toFinset ≃ fanBases P.marks R.val :=
    Equiv.subtypeEquivRight (fun _ => hB.mem_toFinset)
  refine ⟨hB.toFinset, fun i => baseLeft (e i), fun i => baseRight (e i),
    fun i => (base_spec (e i)).1, fun i => (base_spec (e i)).2,
    fun i => fanTriangle_determinant_ne P R (e i), ?_⟩
  rw [e.surjective.iUnion_comp (fun i => triangle (P.center R).val (baseLeft i) (baseRight i))]
  exact native_eq_fanTriangles P R

end Bolza.PaperSkeleton.BersDraft.CutMeshFanCoverage
