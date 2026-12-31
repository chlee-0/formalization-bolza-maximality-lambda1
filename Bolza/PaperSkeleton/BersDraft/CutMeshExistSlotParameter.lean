/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseSlotContact
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegular
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter

open Set Topology Convexity Model Geodesics
open CutMeshCellRealization CutMeshClosedFan CutMeshFaceSlots CutMeshExistCorners
open CutMeshEqualityPantsEdgeInterval CutMeshExistSlotClosure CutMeshPolygonMarks
open CutMeshExistBaseRegular CutMeshExistBaseSlotContact CutMeshRadialIncidence
open CutMeshRadialSlotImages CutMeshTriangleBoundary CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartNativeHalfspaces ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem pathPoint_injective {p r : ℍ} (hne : p ≠ r) : Function.Injective (pathPoint p r) := by
  intro s t h
  have hc := congrArg coordinates h
  rw [coordinates_pathPoint, coordinates_pathPoint, ← AffineMap.lineMap_apply_module,
    ← AffineMap.lineMap_apply_module] at hc
  exact Subtype.ext (AffineMap.lineMap_injective ℝ (coordinates_injective.ne hne) hc)

private def pathInSpoke (p r : ℍ) (t : unitInterval) : spoke p r :=
  ⟨pathPoint p r t, t.val, t.property.1, t.property.2, coordinates_pathPoint p r t⟩

/-- Interpolation gives the closed interval of the actual native spoke. -/
@[no_expose] def spokeChart (p r : ℍ) (hne : p ≠ r) : unitInterval ≃ₜ spoke p r := by
  have hb : Function.Bijective (pathInSpoke p r) := by
    constructor
    · intro s t h
      exact pathPoint_injective hne (congrArg (fun u : spoke p r => u.val) h)
    · rintro ⟨u, t, ht, ht', hu⟩
      refine ⟨⟨t, ht, ht'⟩, Subtype.ext (coordinates_injective ?_)⟩
      exact (coordinates_pathPoint p r ⟨t, ht, ht'⟩).trans hu.symm
  have hc : Continuous (pathInSpoke p r) := (pathPoint_continuous p r).subtype_mk _
  exact (Equiv.ofBijective (pathInSpoke p r) hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem spokeChart_coordinates (p r : ℍ) (hne : p ≠ r) (t : unitInterval) :
    coordinates (spokeChart p r hne t).val =
      (1 - t.val) • coordinates p + t.val • coordinates r := by
  change coordinates (pathPoint p r t) = _
  exact coordinates_pathPoint p r t

theorem spokeChart_open (p r : ℍ) (hne : p ≠ r) (t : unitInterval) :
    (spokeChart p r hne t).val ∈ openSpoke p r ↔ t.val ∈ Ioo (0 : ℝ) 1 := by
  change coordinates (spokeChart p r hne t).val ∈ openSegment ℝ (coordinates p) (coordinates r) ↔ _
  rw [spokeChart_coordinates, openSegment_eq_image]
  constructor
  · rintro ⟨s, hs, he⟩
    change (1 - s) • coordinates p + s • coordinates r =
      (1 - t.val) • coordinates p + t.val • coordinates r at he
    rw [← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module] at he
    exact AffineMap.lineMap_injective ℝ (coordinates_injective.ne hne) he ▸ hs
  · intro ht
    exact ⟨t.val, ht, rfl⟩

private theorem edgeInterval_positive (t : EdgeDomain) :
    t ∈ positiveWeights ↔ (edgeInterval t).val ∈ Ioo (0 : ℝ) 1 := by
  rw [edgeInterval_val]
  change (∀ j, 0 < t.weights j) ↔ 0 < t.weights 1 ∧ t.weights 1 < 1
  constructor
  · intro h
    exact ⟨h 1, by linarith only [h 0, t.total_fin_two]⟩
  · intro h j
    fin_cases j
    · change 0 < t.weights 0
      linarith only [h.2, t.total_fin_two]
    · exact h.1

/-- Each edge occurrence has its own upstairs interval parameter. -/
def slotChart (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    EdgeDomain ≃ₜ faceSlot P q i :=
  edgeInterval.trans (spokeChart _ _ (faceSlot_endpoint_ne P q i))

theorem slotChart_coordinates (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (t : EdgeDomain) :
    coordinates (slotChart P q i t).val =
      (1 - t.weights 1) • coordinates (faceCorner P q i) +
        t.weights 1 • coordinates (faceCorner P q (i + 1)) := by
  change coordinates (spokeChart _ _ (faceSlot_endpoint_ne P q i) (edgeInterval t)).val = _
  rw [spokeChart_coordinates, edgeInterval_val]

theorem slotChart_open (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3)
    (t : EdgeDomain) : (slotChart P q i t).val ∈ openFaceSlot P q i ↔ t ∈ positiveWeights :=
  (spokeChart_open _ _ (faceSlot_endpoint_ne P q i) (edgeInterval t)).trans (edgeInterval_positive t).symm

def slotPoint (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3)
    (t : EdgeDomain) : faceDomain P q :=
  ⟨(slotChart P q i t).val, faceSlot_subset_faceDomain P q i (slotChart P q i t).property⟩

def fanSlotMap (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    C(EdgeDomain, X.carrier) :=
  ⟨closedFaceMap P q ∘ slotPoint P q i, (closedFaceMap_continuous P q).comp
    ((continuous_subtypeVal.comp (slotChart P q i).continuous).subtype_mk _)⟩

theorem fanSlotMap_range (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    range (fanSlotMap P q i) = closedSlotImage P q i := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨slotPoint P q i t, (slotChart P q i t).property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (slotChart P q i).surjective ⟨u.val, hu⟩
    have hv : slotPoint P q i t = u := Subtype.ext (congrArg (fun z : faceSlot P q i => z.val) ht)
    exact ⟨t, congrArg (closedFaceMap P q) hv⟩

theorem fanSlotMap_open_image (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    fanSlotMap P q i '' positiveWeights = openSlotImage P q i := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨slotPoint P q i t, (slotChart_open P q i t).mpr ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hu' : u.val ∈ faceSlot P q i := ((openFaceSlot_eq_sdiff P q i).le hu).1
    obtain ⟨t, ht⟩ := (slotChart P q i).surjective ⟨u.val, hu'⟩
    have hv : (slotChart P q i t).val = u.val := congrArg (fun z : faceSlot P q i => z.val) ht
    exact ⟨t, (slotChart_open P q i t).mp (hv.symm ▸ hu),
      congrArg (closedFaceMap P q) (Subtype.ext hv)⟩

/-- Each actual edge occurrence is injective on its open parameter interval. -/
theorem fanSlotMap_injOn (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    InjOn (fanSlotMap P q i) positiveWeights := by
  intro t ht s hs he
  let u := slotPoint P q i t
  let v := slotPoint P q i s
  have hu : u.val ∈ openFaceSlot P q i := (slotChart_open P q i t).mpr ht
  have hv : v.val ∈ openFaceSlot P q i := (slotChart_open P q i s).mpr hs
  have h : closedFaceMap P q u = closedFaceMap P q v := he
  apply (slotChart P q i).injective
  apply Subtype.ext
  change u.val = v.val
  by_cases hi : i = 1
  · subst i
    exact projection_injOn_openBase P q hu hv
      (native_projection_eq_of_closedFace_contact P (u := u) (v := v) h)
  · exact (radialContact_eq_lift_and_region P (u := u) (v := v) (radialEnd_mem_frontier P q i)
      ((openFaceSlot_eq_radial P q i hi).le hu) h).1

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter
