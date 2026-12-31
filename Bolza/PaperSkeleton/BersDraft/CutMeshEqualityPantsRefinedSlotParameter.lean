/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotCount

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotParameter

open Set Topology Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeSideCounts
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsRefinedCutIncidence
open CutMeshEqualityPantsRefinedSimplexSides CutMeshEqualityPantsRefinedCWStrata
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

theorem refined_open_edge_nonempty (S : RefinedFace P k n) (i : Fin 3) :
    (refinedOpenEdgeImage S i).Nonempty := by
  let a := nativeCorner S.2.val i
  let b := nativeCorner S.2.val (i + 1)
  let w := HyperellipticMidpoint.midpoint a b
  have ho : w ∈ openSpoke a b := midpoint_mem_openSpoke a b
  have hw : w ∈ S.2.val.region :=
    edge_spoke_subset_region (cyclicSlot_mem S.2.val i) (openSpoke_subset_spoke a b ho)
  let u := parentPoint S ⟨w, hw⟩
  exact ⟨closedFaceMap P S.1.val u, u, ho, rfl⟩

/-- Two occurrences with the same open trace use a common closed
edge parameter, including the endpoints. -/
theorem exists_refinedSlotParameter (S U : RefinedFace P k n) (i j : Fin 3)
    (h : refinedOpenEdgeImage S i = refinedOpenEdgeImage U j) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain, ∀ t, refinedSlotMap S i t = refinedSlotMap U j (E t) := by
  obtain ⟨y, hy⟩ := refined_open_edge_nonempty S i
  obtain ⟨u, hu, he⟩ := hy
  obtain ⟨v, hv, hf⟩ := h.le (show y ∈ refinedOpenEdgeImage S i from ⟨u, hu, he⟩)
  let hS := cyclicSlot_mem S.2.val i
  let hU := cyclicSlot_mem U.2.val j
  obtain ⟨g, _, hclosed, _, hcut⟩ := refined_edges_attach_of_open_contact P n
    S.2.property U.2.property hS hU hu hv (he.trans hf.symm)
  let G : ℍ ≃ₜ ℍ := (g : ℍ ≃ᵢ ℍ).toHomeomorph
  let a := nativeCorner S.2.val i
  let b := nativeCorner S.2.val (i + 1)
  let d := nativeCorner U.2.val j
  let e := nativeCorner U.2.val (j + 1)
  let H : spoke a b ≃ₜ spoke d e := (G.image (spoke a b)).trans (Homeomorph.setCongr hclosed)
  let L := refinedEdgeChart S hS
  let R := refinedEdgeChart U hU
  let E := L.trans (H.trans R.symm)
  have hval (t : EdgeDomain) : (R (E t)).val = (g : ℍ ≃ᵢ ℍ) (L t).val := by
    change (R (R.symm (H (L t)))).val = (H (L t)).val
    exact congrArg Subtype.val (R.apply_symm_apply (H (L t)))
  refine ⟨E, fun t => Subtype.ext ?_⟩
  let w := parentPoint S (refinedEdgePoint S hS t)
  let z := parentPoint U (refinedEdgePoint U hU (E t))
  change closedFaceMap P S.1.val w = closedFaceMap P U.1.val z
  exact hcut w z (L t).property (hval t).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotParameter
