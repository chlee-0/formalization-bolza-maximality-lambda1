/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutNumberedLeafReadout
public import Bolza.TorusTwoHoledCutPhysicalReadout
import Bolza.TorusSideHandleDevelopedPatchChart
import Bolza.ThinPartCellGluing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoarseSlotIncidence

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
open ThinPartNativeDirichlet ThinPartEmbeddedCollar ThinPartCellGluing ThinPartFanTriangles
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutCoherentFaces TorusTwoHoledCutFanInteriorContact
open TorusTwoHoledCutNumberedLeafReadout TorusTwoHoledCutPhysicalReadout
open TorusSideHandleAffineSlots TorusSideHandleAffineCompression TorusSideHandleDevelopedPatchChart
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o} {d : ℕ}

theorem coarse_eq_of_projected_contact {p r : Face P} {u v : ℍ}
    (hu : u ∈ interior (nativeTriangle P p).region) (hv : v ∈ (nativeTriangle P r).region)
    (he : X.projection u = X.projection v) : p = r ∧ u = v := by
  have hm (q : Face P) : (nativeTriangle P q).region ⊆ cell X.group o := by
    rw [← triangles_cover_cell P]
    exact subset_iUnion (fun j : Face P => (nativeTriangle P j).region) q
  have hp : ambientProjection X.group u = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq u).trans (he.trans (X.projection_eq v).symm))
  have huv : u = v :=
    (interior_fiber_unique X.group X.disjoint o u v
      (interior_mono (hm p) hu) (hm r hv) hp).symm
  subst v
  exact ⟨parent_eq_of_interior_contact hu hv, rfl⟩

theorem projected_contact_of_distinct_parents {p r : RefinedFace P d} (hpr : p.1 ≠ r.1)
    {u v : ℍ} (hu : u ∈ p.2.val.region) (hv : v ∈ r.2.val.region)
    (he : X.projection u = X.projection v) :
    u ∉ interior (nativeTriangle P p.1).region ∧ v ∉ interior (nativeTriangle P r.1).region := by
  exact ⟨fun h => hpr (coarse_eq_of_projected_contact h
      (NativeTriangle.descendant_region_subset r.2.property hv) he).1,
    fun h => hpr (coarse_eq_of_projected_contact h
      (NativeTriangle.descendant_region_subset p.2.property hu) he.symm).1.symm⟩

variable {A : Collars c} {C : CompatibleCore A} {L : ClosedFaces C P d} {k : Fin C.core.count}

private theorem param_mem_leaf (H : Coherence L) (q : RefinedFace P d) (t : FaceDomain) :
    patchParam (L.patch q) t ∈ q.2.val.region := by
  have h := patchParam_mem_triangle (L.patch q) t
  rw [(H.vertices q).1, (H.vertices q).2.1, (H.vertices q).2.2] at h
  exact h

/-- Any literal contact between distinct parents is on both coarse
boundaries. This applies to slots and corners by using their face
parameters, and keeps the same projected native points. -/
theorem distinct_parent_contact_of_sideMap (H : Coherence L) (p r : SideFace L k)
    (hne : p.val.1 ≠ r.val.1) (t u : FaceDomain)
    (he : sideMap L k p t = sideMap L k r u) :
    X.projection (patchParam (L.patch p.val) t) = X.projection (patchParam (L.patch r.val) u) ∧
      patchParam (L.patch p.val) t ∉ interior (nativeTriangle P p.val.1).region ∧
      patchParam (L.patch r.val) u ∉ interior (nativeTriangle P r.val.1).region := by
  obtain ⟨F, hF, _⟩ := exists_physical_readout C k
  have hp := (sideMap_readout H p F hF t).symm.trans ((congrArg F he).trans (sideMap_readout H r F hF u))
  exact ⟨hp, projected_contact_of_distinct_parents hne
    (param_mem_leaf H p.val t) (param_mem_leaf H r.val u) hp⟩

end Bolza.TorusTwoHoledCutCoarseSlotIncidence
