/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter
import Bolza.ThinPartCellRadial
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization

open Set Topology Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshFaceSlots CutMeshExistSlotParameter
open CutMeshEqualityPantsEdgeInterval CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartCellRadial ThinPartFanTriangles ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem closure_native_openSlot (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : closure (openFaceSlot P q i) = faceSlot P q i := by
  unfold openFaceSlot openSpoke faceSlot
  rw [← coordinates_openMap.preimage_closure_eq_closure_preimage coordinates_continuous,
    closure_openSegment]
  ext u
  exact (spoke_mem_iff _ _ _).symm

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

theorem edgePositive_dense : Dense (positiveWeights : Set EdgeDomain) := by
  let f : EdgeDomain → ℝ := Subtype.val ∘ edgeInterval
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp edgeInterval.isEmbedding
  have himage : f '' positiveWeights = Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (edgeInterval_positive t).mp ht
    · intro hy
      obtain ⟨t, he⟩ := edgeInterval.surjective ⟨y, ⟨hy.1.le, hy.2.le⟩⟩
      have ht : (edgeInterval t).val = y := congrArg (fun z : unitInterval => z.val) he
      exact ⟨t, (edgeInterval_positive t).mpr (ht.symm ▸ hy), ht⟩
  intro t
  rw [hf.closure_eq_preimage_closure_image, himage, closure_Ioo zero_ne_one]
  exact (edgeInterval t).property

/-- Transport of native open slots determines a homeomorphism of the closed
parameter intervals. The homeomorphism retains the native transport on the rim. -/
theorem exists_slotReparametrization (P : MarkedPolygonFamily A D x) (q r : FanFace P)
    (i j : Fin 3) (H : ℍ ≃ₜ ℍ) (h : H '' openFaceSlot P q i = openFaceSlot P r j) :
    ∃ E : EdgeDomain ≃ₜ EdgeDomain,
      (∀ t, (slotChart P r j (E t)).val = H (slotChart P q i t).val) ∧
      (∀ t, E t ∈ positiveWeights ↔ t ∈ positiveWeights) := by
  have hc : H '' faceSlot P q i = faceSlot P r j := by
    rw [← closure_native_openSlot P q i, ← closure_native_openSlot P r j, H.image_closure, h]
  let F : faceSlot P q i ≃ₜ faceSlot P r j :=
    (H.image (faceSlot P q i)).trans (Homeomorph.setCongr hc)
  let E := (slotChart P q i).trans (F.trans (slotChart P r j).symm)
  have hval (t : EdgeDomain) : (slotChart P r j (E t)).val = H (slotChart P q i t).val := by
    change (slotChart P r j ((slotChart P r j).symm (F (slotChart P q i t)))).val =
      (F (slotChart P q i t)).val
    have he := (slotChart P r j).apply_symm_apply (F (slotChart P q i t))
    exact congrArg (fun z : faceSlot P r j => z.val) he
  refine ⟨E, hval, fun t => ?_⟩
  rw [← slotChart_open P r j (E t), ← slotChart_open P q i t, hval]
  constructor
  · intro ht
    rw [← h] at ht
    obtain ⟨z, hz, he⟩ := ht
    exact H.injective he ▸ hz
  · intro ht
    rw [← h]
    exact mem_image_of_mem H ht

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
