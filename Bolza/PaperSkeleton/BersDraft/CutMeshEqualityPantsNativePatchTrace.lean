/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSubtriangle
public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.ThetaFamily.OrbitSurface.NativeTransport
import Bolza.ThinPartQuotientNullity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace

open Set Filter MeasureTheory Model Geodesics
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure
open ThinPartTriangleSquare ThinPartEmbeddedCollar
open CutTopologyTriangleProjection CutMeshEqualityPantsNativeSubtriangle
open CutMeshPolygonMarks CutMeshClosedFan CutMeshFaceFibres CutMeshTriangleBoundary
open CutTopologyPolygonBoundary CutTopologyPolygonCollarSign CutTopologyPolygonClosedMap
open CutTopologyPolygonInteriorDomain
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ClosedGeodesicsLoops (projection_continuous)
open ThetaFamily.OrbitSurface.NativeTransport (quotient_volume)
open scoped UpperHalfPlane

private theorem projection_spoke_null (X : Surface) (u v : ℍ) :
    Model.volume X (X.projection '' spoke u v) = 0 := by
  have hm : MeasurableSet (X.projection '' spoke u v) :=
    ((spoke_compact u v).image (projection_continuous X)).measurableSet
  have hcomp : X.quotient ∘ ambientProjection X.group = X.projection := funext X.projection_eq
  have he : X.projection '' spoke u v =
      X.quotient '' (ambientProjection X.group '' spoke u v) := by
    rw [← hcomp, image_comp]
  have hmq : MeasurableSet (X.quotient '' (ambientProjection X.group '' spoke u v)) := by
    rwa [← he]
  rw [he, ← (quotient_volume X).map_eq, Measure.map_apply (quotient_volume X).measurable hmq,
    preimage_image_eq _ X.quotient.injective]
  exact ThinPartQuotientNullity.projection_compact_null X.group X.disjoint
    (ThinPartIsometryAnalytic.groups_analytic X.group) (spoke u v)
    (spoke_compact u v) (spoke_null u v)

/-- The closed native triangle and its open face have the same projected
trace almost everywhere. The discarded faces are the three native spokes. -/
theorem projected_triangle_ae_interior (X : Surface) (u v w : ℍ)
    (h : determinant u v w ≠ 0) :
    X.projection '' triangle u v w =ᵐ[Model.volume X]
      X.projection '' interior (triangle u v w) := by
  have hnull : Model.volume X (X.projection '' (triangle u v w \ interior (triangle u v w))) = 0 := by
    rw [triangle_sdiff_interior_eq_spokes u v w h, image_union, image_union]
    exact measure_union_null (projection_spoke_null X u v)
      (measure_union_null (projection_spoke_null X v w) (projection_spoke_null X u w))
  have hne : ∀ᵐ y ∂Model.volume X, y ∉ X.projection '' (triangle u v w \ interior (triangle u v w)) := by
    apply ae_iff.mpr
    have he : {y : X.carrier | ¬ y ∉ X.projection '' (triangle u v w \ interior (triangle u v w))} =
        X.projection '' (triangle u v w \ interior (triangle u v w)) := by
      ext y
      simp only [mem_setOf_eq, not_not]
    rw [he]
    exact hnull
  filter_upwards [hne] with y hy
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hz' : z ∈ interior (triangle u v w)
    · exact ⟨z, hz', rfl⟩
    · exact (hy ⟨z, ⟨hz, hz'⟩, rfl⟩).elim
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, interior_subset hz, rfl⟩

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

private theorem fan_face_off_cuff (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u : faceDomain P q) (hu : u.val ∈ interior (faceDomain P q)) :
    X.projection u.val ∈ cuffComplement c :=
  projection_mem_cuffComplement_of_coordinates_mem_interior (P.center q.1).property.1
    (coordinates_mem_regionInterior_of_mem_faceInterior P q hu)

private theorem closed_face_compression (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u : faceDomain P q) (hu : X.projection u.val ∈ cuffComplement c) :
    closedFaceMap P q u = (P.core.compression ⟨X.projection u.val, hu⟩).val := by
  have he : polygonProjection (fanPolygonPoint P q u) = X.projection u.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q u)
  have hpre : polygonProjection (fanPolygonPoint P q u) ∈ cuffComplement c := by
    rw [he]
    exact hu
  exact ((P.closedMap q.1).offCuff (fanPolygonPoint P q u) hpre).trans
    (congrArg (fun z : cuffComplement c => (P.core.compression z).val) (Subtype.ext he))

/-- On any subset of the native open face, projection and the actual
closed cell map have the same trace through the core compression. -/
theorem projected_face_trace (P : MarkedPolygonFamily A D o) (q : FanFace P)
    {S : Set ℍ} (hS : S ⊆ interior (faceDomain P q)) :
    X.projection '' S =
      {y | ∃ hy : y ∈ cuffComplement c,
        (P.core.compression ⟨y, hy⟩).val ∈
          closedFaceMap P q '' ((Subtype.val : faceDomain P q → ℍ) ⁻¹' S)} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    let u : faceDomain P q := ⟨z, interior_subset (hS hz)⟩
    have hu := fan_face_off_cuff P q u (hS hz)
    exact ⟨hu, u, hz, closed_face_compression P q u hu⟩
  · rintro ⟨hy, u, hu, hEq⟩
    have hp := fan_face_off_cuff P q u (hS hu)
    have he := (closed_face_compression P q u hp).symm.trans hEq
    have hval := P.core.compression.injective (Subtype.ext he)
    exact ⟨u.val, hu, congrArg (fun z : cuffComplement c => z.val) hval⟩

/-- Each sufficiently small nondegenerate refinement triangle has a
native branch and the almost-everywhere trace on the same realized cut. -/
theorem exists_small_fan_triangle_patch_trace (P : MarkedPolygonFamily A D o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : FanFace P) (u v w : faceDomain P q),
      dist (coordinates v.val) (coordinates u.val) < δ →
      dist (coordinates w.val) (coordinates u.val) < δ →
      determinant u.val v.val w.val ≠ 0 →
      ∃ T : TrianglePatch X, T.x = u.val ∧ T.p = v.val ∧ T.q = w.val ∧
        T.face =ᵐ[Model.volume X]
          {y | ∃ hy : y ∈ cuffComplement c,
            (P.core.compression ⟨y, hy⟩).val ∈ closedFaceMap P q ''
              ((Subtype.val : faceDomain P q → ℍ) ⁻¹' interior (triangle u.val v.val w.val))} := by
  obtain ⟨δ, hδ, hpatch⟩ := exists_small_fan_triangle_patches P
  refine ⟨δ, hδ, fun q u v w hv hw hn => ?_⟩
  obtain ⟨T, hx, hp, hq⟩ := hpatch q u v.val w.val hv hw hn
  refine ⟨T, hx, hp, hq, ?_⟩
  rw [TrianglePatch.face, hx, hp, hq,
    ← projected_face_trace P q (interior_mono (triangle_in_fan_face P q u v w))]
  exact projected_triangle_ae_interior X u.val v.val w.val hn

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativePatchTrace
