/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistFaceParameter

open Set Topology Convexity Model Geodesics
open CutMeshCellRealization CutMeshClosedFan CutMeshExistCorners CutMeshFaceFibres
open CutMeshFaceSlots CutMeshFanBases CutMeshFanCoverage CutMeshGlobalFaceIncidence CutMeshPolygonMarks
open CutMeshTriangleCoordinates CutMeshTriangleInterior
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartNativeHalfspaces ThinPartTriangleSquare
open scoped UpperHalfPlane BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private abbrev Reference := CutMeshEqualityPantsTriangleCoordinates.triangle

private def affine (P : MarkedPolygonFamily A D x) (q : FanFace P) :=
  faceAffine (P.center q.1).val (baseLeft q.2) (baseRight q.2)

private def weights (P : MarkedPolygonFamily A D x) (q : FanFace P) :=
  faceWeights (P.center q.1).val (baseLeft q.2) (baseRight q.2)

private theorem affine_eq_sum (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u v : ℝ) :
    affine P q (u, v) =
      ∑ j : Fin 3, (![1 - u - v, u, v] : Fin 3 → ℝ) j • coordinates (faceCorner P q j) := by
  rw [Fin.sum_univ_three] <;> rfl

private theorem exists_affinePoint (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (t : Reference) : ∃ y : faceDomain P q, coordinates y.val = affine P q t.val := by
  let w : Fin 3 → ℝ := ![1 - t.val.1 - t.val.2, t.val.1, t.val.2]
  have hnonneg (j : Fin 3) : 0 ≤ w j := by
    fin_cases j
    · change 0 ≤ 1 - t.val.1 - t.val.2
      linarith only [t.property.2.2]
    · exact t.property.1
    · exact t.property.2.1
  have hsum : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - t.val.1 - t.val.2 + t.val.1 + t.val.2 = 1
    ring
  have hmem (j : Fin 3) :
      coordinates (faceCorner P q j) ∈ coordinates '' ThinPartNativeDirichlet.cell X.group x :=
    mem_image_of_mem coordinates (faceLift_mem_cell P q (cornerPoint P q j))
  have h : (∑ j : Fin 3, w j • coordinates (faceCorner P q j)) ∈
      coordinates '' ThinPartNativeDirichlet.cell X.group x :=
    (cell_image_convex X.group x).sum_mem (t := Finset.univ)
    (fun j _ => hnonneg j) hsum (fun j _ => hmem j)
  obtain ⟨y, _, hy⟩ := h
  have he : coordinates y = affine P q t.val := by
    change coordinates y = affine P q (t.val.1, t.val.2)
    rw [affine_eq_sum P q t.val.1 t.val.2]
    exact hy
  exact ⟨⟨y, t.val.1, t.val.2, t.property.1, t.property.2.1, t.property.2.2, he⟩, he⟩

private def toReference (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) : Reference :=
  ⟨weights P q (coordinates u.val),
    (triangle_eq_preimage_weights _ _ _ (fanTriangle_determinant_ne P q.1 q.2)).le u.property⟩

private theorem toReference_bijective (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    Function.Bijective (toReference P q) := by
  have hd := fanTriangle_determinant_ne P q.1 q.2
  constructor
  · intro u v he
    have h : weights P q (coordinates u.val) = weights P q (coordinates v.val) :=
      congrArg (fun t : Reference => t.val) he
    apply Subtype.ext
    apply coordinates_injective
    simpa only [affine, weights, faceAffine_weights _ _ _ hd] using congrArg (affine P q) h
  · intro t
    obtain ⟨u, hu⟩ := exists_affinePoint P q t
    refine ⟨u, Subtype.ext ?_⟩
    change weights P q (coordinates u.val) = t.val
    rw [hu]
    exact faceWeights_affine _ _ _ hd _

private def referenceChart (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    faceDomain P q ≃ₜ Reference := by
  letI faceCompact : CompactSpace (faceDomain P q) :=
    isCompact_iff_compactSpace.mp (triangle_compact _ _ _)
  have hc : Continuous (toReference P q) :=
    ((continuous_faceWeights _ _ _).comp (coordinates_continuous.comp continuous_subtypeVal)).subtype_mk _
  exact (Equiv.ofBijective (toReference P q) (toReference_bijective P q)).toHomeomorphOfContinuousClosed
    hc hc.isClosedMap

/-- The standard triangle parametrizes the literal upstairs triangle of the fan. -/
@[no_expose] def fanSimplexChart (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    FaceDomain ≃ₜ faceDomain P q :=
  CutMeshEqualityPantsTriangleCoordinates.triangleChart.trans (referenceChart P q).symm

theorem fanSimplexChart_coordinates (P : MarkedPolygonFamily A D x) (q : FanFace P) (t : FaceDomain) :
    coordinates (fanSimplexChart P q t).val =
      faceAffine (P.center q.1).val (baseLeft q.2) (baseRight q.2) (t.weights 1, t.weights 2) := by
  let G := referenceChart P q
  let F := CutMeshEqualityPantsTriangleCoordinates.triangleChart
  have h : G (fanSimplexChart P q t) = F t := by
    change G (G.symm (F t)) = F t
    exact G.apply_symm_apply (F t)
  have he : weights P q (coordinates (fanSimplexChart P q t).val) = (t.weights 1, t.weights 2) :=
    (congrArg (fun z : Reference => z.val) h).trans
      (CutMeshEqualityPantsTriangleCoordinates.triangleChart_val t)
  have ha := congrArg (affine P q) he
  simpa only [affine, weights, faceAffine_weights _ _ _ (fanTriangle_determinant_ne P q.1 q.2)] using ha

theorem fanSimplexChart_interior (P : MarkedPolygonFamily A D x) (q : FanFace P) (t : FaceDomain) :
    (fanSimplexChart P q t).val ∈ interior (faceDomain P q) ↔ t ∈ positiveWeights := by
  have hd := fanTriangle_determinant_ne P q.1 q.2
  show ((fanSimplexChart P q t).val ∈
    interior (ThinPartFanTriangles.triangle (P.center q.1).val (baseLeft q.2) (baseRight q.2))) ↔ _
  have h := mem_triangle_interior_iff_weights _ _ _ hd (fanSimplexChart P q t).val
  dsimp only at h
  rw [fanSimplexChart_coordinates, faceWeights_affine _ _ _ hd] at h
  have hp := CutMeshEqualityPantsTriangleCoordinates.triangleChart_positive t
  rw [CutMeshEqualityPantsTriangleCoordinates.triangleChart_val] at hp
  exact h.trans hp.symm

/-- The face map on the cut retains the actual barycentric parameters. -/
def fanSimplexMap (P : MarkedPolygonFamily A D x) (q : FanFace P) : C(FaceDomain, X.carrier) :=
  ⟨closedFaceMap P q ∘ fanSimplexChart P q,
    (closedFaceMap_continuous P q).comp (fanSimplexChart P q).continuous⟩

theorem fanSimplexMap_range (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    range (fanSimplexMap P q) = range (closedFaceMap P q) := by
  change range (closedFaceMap P q ∘ fanSimplexChart P q) = _
  rw [range_comp, (fanSimplexChart P q).surjective.range_eq, image_univ]

theorem fanSimplexMaps_cover_piece (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :
    (⋃ q : {q : FanFace P // P.component q.1 = k}, range (fanSimplexMap P q.val)) = P.core.piece k := by
  simpa only [fanSimplexMap_range] using closedFaces_cover_piece P k

theorem fanSimplexMap_open_image (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    fanSimplexMap P q '' positiveWeights =
      closedFaceMap P q '' (Subtype.val ⁻¹' interior (faceDomain P q)) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fanSimplexChart P q t, (fanSimplexChart_interior P q t).mpr ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := (fanSimplexChart P q).surjective u
    exact ⟨t, (fanSimplexChart_interior P q t).mp hu, rfl⟩

theorem fanSimplexMaps_open_disjoint (P : MarkedPolygonFamily A D x) :
    Pairwise (fun q r : FanFace P => Disjoint
      (fanSimplexMap P q '' positiveWeights) (fanSimplexMap P r '' positiveWeights)) := by
  intro q r hqr
  rw [fanSimplexMap_open_image, fanSimplexMap_open_image]
  exact openFaces_pairwise_disjoint P hqr

theorem fanSimplexMap_injOn (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    InjOn (fanSimplexMap P q) positiveWeights := by
  intro t ht u hu h
  have he : fanSimplexChart P q t = fanSimplexChart P q u :=
    closedFaceMap_injective_on_interior P q ((fanSimplexChart_interior P q t).mpr ht)
      ((fanSimplexChart_interior P q u).mpr hu) h
  exact (fanSimplexChart P q).injective he

end Bolza.PaperSkeleton.BersDraft.CutMeshExistFaceParameter
