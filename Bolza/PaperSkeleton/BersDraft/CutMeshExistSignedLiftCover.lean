/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedGraphCover
public import Bolza.PaperSkeleton.BersDraft.CutTopologySignedTubeExtension
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedNeighborhood
import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonFibres
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedLiftCover

open Set Filter Metric Topology Model Geodesics
open ClosedGeodesicsLoops (projection_continuous)
open Straightening.Simplicity (projection_eq_iff_deck)
open CutMeshClosedFan CutMeshPolygonMarks CutMeshPolygonFibres CutMeshFaceFibres
open CutMeshExistRefinedFaces CutMeshExistRefinedGraphCover CutMeshExistSignedNeighborhood
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open CutTopologySignedTubeExtension CutTopologySignedEdgeCopies CutTopologyHalfPatches
open CutTopologyPolygonClosedMap CutTopologyPolygonInteriorDomain CutTopologyCoreFrontier
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- The weak radial side of the chosen cuff, lifted through the actual
projection. At radius zero it retains the selected bank. -/
def signedLiftDomain (D : CuffCollars c) (a : Fin 3 × Bool) : Set ℍ :=
  {u | ∃ hu : X.projection u ∈ D.tube a.1,
    0 ≤ signedValue a.2 (tubeRadius D a.1 ⟨X.projection u, hu⟩)}

def signedLiftTubePoint (D : CuffCollars c) (a : Fin 3 × Bool) (u : signedLiftDomain D a) :
    D.tube a.1 := ⟨X.projection u.val, u.property.choose⟩

def signedLiftChart (D : CuffCollars c) (a : Fin 3 × Bool) (u : signedLiftDomain D a) : X.carrier :=
  signedTubeExtension D a.1 a.2 (signedLiftTubePoint D a u)

theorem signedLiftChart_continuous (D : CuffCollars c) (a : Fin 3 × Bool) :
    Continuous (signedLiftChart D a) :=
  (signedTubeExtension_continuous D a.1 a.2).comp
    (((projection_continuous X).comp continuous_subtypeVal).subtype_mk _)

theorem signedLiftChart_mem_core (D : CuffCollars c) (a : Fin 3 × Bool) (u : signedLiftDomain D a) :
    signedLiftChart D a u ∈ truncatedCore D :=
  signedTubeExtension_mem_core D a.1 a.2 (signedLiftTubePoint D a u)

/-- A closed face point mapped to the given signed cuff copy has the
original source cuff point as its projection. -/
theorem faceMap_projection_eq_of_signed (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (w : faceDomain P q) (a : Fin 3 × Bool) (y : range (c a.1).path)
    (he : closedFaceMap P q w = signedCuffPoint D a.1 a.2 y) :
    X.projection w.val = y.val := by
  let p := fanPolygonPoint P q w
  have hpr : polygonProjection p = X.projection w.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q w)
  have ha : closedFaceMap P q w ∈ boundary D a := by
    rw [he]
    rcases a with ⟨i, b⟩
    exact mem_range_self _
  rcases closedMap_interior_or_signed (P.closedMap q.1) (P.center q.1).property.2 p with
    ⟨_, hi⟩ | ⟨b, hb, hs⟩
  · have hfront : closedFaceMap P q w ∈ frontier (truncatedCore D) := by
      rw [truncatedCore_frontier]
      exact mem_iUnion.mpr ⟨a, ha⟩
    exact (hfront.2 hi).elim
  · have hcb : closedFaceMap P q w ∈ boundary D b := by
      change (P.closedMap q.1).map p ∈ boundary D b
      rw [hs]
      rcases b with ⟨i, a'⟩
      exact mem_range_self _
    have hba : b = a := by
      by_contra hne
      exact Set.disjoint_left.mp (boundary_pairwise_disjoint D hne) hcb ha
    subst b
    have hs' : signedCuffPoint D a.1 a.2 ⟨polygonProjection p, hb⟩ = signedCuffPoint D a.1 a.2 y :=
      hs.symm.trans he
    exact hpr.symm.trans (congrArg Subtype.val ((signedCuffPoint_injective D a.1 a.2) hs'))

theorem exists_refinedGraph_at_signedLift (P : MarkedPolygonFamily A D o) (k : Fin P.core.count)
    (n : ℕ) (a : Fin 3 × Bool) (u : signedLiftDomain D a)
    (hk : signedLiftChart D a u ∈ P.core.piece k) :
    ∃ (s : RefinedFace P k n) (g : X.group),
      (u.val, signedLiftChart D a u) ∈ refinedGraph s g := by
  let v := signedLiftTubePoint D a u
  by_cases hr : tubeRadius D a.1 v = 0
  · have hproj : X.projection u.val ∈ range (c a.1).path := (tubeRadius_eq_zero_iff D a.1 v).mp hr
    let y : range (c a.1).path := ⟨X.projection u.val, hproj⟩
    have hchart : signedLiftChart D a u = signedCuffPoint D a.1 a.2 y :=
      signedTubeExtension_at_cuff D a.1 a.2 y
    let p : P.core.piece k := ⟨signedLiftChart D a u, hk⟩
    have hp : p ∈ ⋃ s : RefinedFace P k n, range (refinedFaceMap s) :=
      (refinedFaces_cover_piece P k n).symm.le (mem_univ p)
    obtain ⟨s, w, hw⟩ := mem_iUnion.mp hp
    have he : closedFaceMap P s.1.val (parentPoint s w) = signedCuffPoint D a.1 a.2 y :=
      (congrArg (fun z : P.core.piece k => z.val) hw).trans hchart
    obtain ⟨g, hg⟩ := (projection_eq_iff_deck X w.val u.val).mp
      (faceMap_projection_eq_of_signed P s.1.val (parentPoint s w) a y he)
    exact ⟨s, g, w, Prod.ext hg (congrArg (fun z : P.core.piece k => z.val) hw)⟩
  · have hne : signedValue a.2 (tubeRadius D a.1 v) ≠ 0 := by
      cases hs : a.2 <;> simpa [signedValue, hs] using hr
    have hnonneg : 0 ≤ signedValue a.2 (tubeRadius D a.1 v) := u.property.choose_spec
    have hu : X.projection u.val ∈ cuffComplement c := signedOpenHalf_subset_offCuff D a
      (mem_signedOpenHalf_of_tubeRadius D a v (lt_of_le_of_ne hnonneg hne.symm))
    have hcomp : (P.core.compression ⟨X.projection u.val, hu⟩).val = signedLiftChart D a u :=
      signedTubeExtension_agrees P.core P.compatible a.1 a.2 v hu hnonneg
    rw [← hcomp] at hk ⊢
    exact exists_refinedGraph_at_compressed P k n u.val hu hk

private theorem piece_neighborhood (C : CutCore D) (k : Fin C.count) {y : X.carrier}
    (hy : y ∈ C.piece k) : ∃ U ∈ 𝓝 y, ∀ w ∈ U, w ∈ truncatedCore D → w ∈ C.piece k := by
  let E := ⋃ j : {j : Fin C.count // j ≠ k}, C.piece j.val
  have hE : IsClosed E := isClosed_iUnion_of_finite (fun j => (C.piece_compact j.val).isClosed)
  have hyE : y ∈ Eᶜ := by
    intro hy'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    exact Set.disjoint_left.mp (C.piece_disjoint j.property) hj hy
  refine ⟨Eᶜ, hE.isOpen_compl.mem_nhds hyE, fun w hw hcore => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (C.piece_union.symm.le hcore)
  by_cases hjk : j = k
  · exact hjk ▸ hj
  · exact (hw (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩)).elim

/-- The developed descendants through a chosen signed cut point cover
a whole relative neighborhood in the actual closed bank lift. -/
theorem exists_refinedSigned_developed_cover (P : MarkedPolygonFamily A D o)
    (k : Fin P.core.count) (n : ℕ) (a : Fin 3 × Bool) (z : signedLiftDomain D a)
    (hz : signedLiftChart D a z ∈ P.core.piece k) :
    ∃ r > 0, ∀ u : signedLiftDomain D a, u.val ∈ ball z.val r →
      ∃ (s : RefinedFace P k n) (g : X.group),
        (z.val, signedLiftChart D a z) ∈ refinedGraph s g ∧
        (u.val, signedLiftChart D a u) ∈ refinedGraph s g := by
  obtain ⟨U, hU, hpiece⟩ := piece_neighborhood P.core k hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((signedLiftChart_continuous D a).continuousAt.preimage_mem_nhds hU)
  obtain ⟨ε, hε, hnear⟩ :=
    exists_refinedGraph_along_chart P k n (signedLiftChart D a) (signedLiftChart_continuous D a) z
  refine ⟨min δ ε, lt_min hδ hε, fun u hu => ?_⟩
  have huδ : u ∈ ball z δ := by
    change u.val ∈ ball z.val δ
    exact ball_subset_ball (min_le_left _ _) hu
  have huε : u.val ∈ ball z.val ε := ball_subset_ball (min_le_right _ _) hu
  have hpieceU := hpiece _ (hsub huδ) (signedLiftChart_mem_core D a u)
  obtain ⟨s, g, hg⟩ := exists_refinedGraph_at_signedLift P k n a u hpieceU
  exact ⟨s, g, hnear u huε s g hg, hg⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedLiftCover
