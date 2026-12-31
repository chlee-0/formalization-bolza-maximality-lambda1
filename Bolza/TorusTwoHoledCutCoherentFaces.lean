/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutLabelledFan
public import Bolza.TorusTwoHoledCutRefinedInteriorContact
import Bolza.ThinPartNativeHalfspaces
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCoherentFaces

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshCellRealization CutTopologyTriangleProjection
open CutMeshEqualityPantsSimplexSides (side_weight_zero)
open ThinPartNativeHalfspaces (coordinates)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedRefinement
open TorusTwoHoledCutCompatibleCore TorusTwoHoledCutClosedPolygon TorusTwoHoledCutClosedLeaf
open TorusTwoHoledCutPolygonFibres TorusTwoHoledCutInjectiveLeaves TorusTwoHoledCutClippedSidePatches
open TorusTwoHoledCutLabelledFan TorusTwoHoledCutRefinedInteriorContact TorusTwoHoledCutSimplexLabels
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {P : MarkedClipping c o} {d : ℕ} {C : CompatibleCore A}

/-- Native pointwise information on the same closed maps as the numbered
fan. The compression is evaluated before forgetting the native lift. -/
structure Coherence (F : ClosedFaces C P d) : Prop where
  vertices : ∀ q, (F.patch q).x = q.2.val.x ∧ (F.patch q).p = q.2.val.y ∧ (F.patch q).q = q.2.val.z
  compression : ∀ q (t : FaceDomain), t ∈ positiveWeights →
    ∃ h : X.projection (leafChart q t).val ∈ C.core.side (F.label q),
      (F.map q t).val = (C.core.compress (F.label q) ⟨X.projection (leafChart q t).val, h⟩).val
  projection_eq : ∀ q r (s t : FaceDomain), (F.map q s).val = (F.map r t).val →
    X.projection (leafChart q s).val = X.projection (leafChart r t).val

theorem exists_coherent_faces (C : CompatibleCore A) (P : MarkedClipping c o) :
    ∃ (d : ℕ) (F : ClosedFaces C P d), Coherence F := by
  classical
  obtain ⟨d, patch, hpatch⟩ := exists_clipped_patches P
  choose k hk using exists_polygon_side C.core P
  let G (q : RefinedFace P d) := Classical.choice (exists_closed_polygon C.compression P q.1.1)
  let label (q : RefinedFace P d) := k q.1.1
  let M (q : RefinedFace P d) := simplexMap C q (G q) (label q) (hk q.1.1)
  let F : ClosedFaces C P d := ⟨label, M, patch,
    fun q => simplexMap_injective C q (G q) (label q) (hk q.1.1) (patch q)
      (hpatch q).1 (hpatch q).2.1 (hpatch q).2.2,
    fun q => simplexMap_patch_trace C q (G q) (label q) (hk q.1.1) (patch q)
      (hpatch q).1 (hpatch q).2.1 (hpatch q).2.2,
    clipped_patches_cover P d patch hpatch⟩
  refine ⟨d, F, ⟨hpatch, fun q t ht => ?_, fun q r s t h => ?_⟩⟩
  · exact simplexMap_open_formula C q (G q) (label q) (hk q.1.1) t ht
  · have he := polygonProjection_eq_of_closed_eq (G q) (G r) (polygonPoint q s) (polygonPoint r t) h
    rwa [project_polygonPoint q s, project_polygonPoint r t] at he

private theorem cast_face_val {i j : Fin C.core.count} (h : i = j)
    (G : C(FaceDomain, C.core.piece i)) (t : FaceDomain) :
    ((cast (congrArg (fun a => C(FaceDomain, C.core.piece a)) h) G :
      C(FaceDomain, C.core.piece j)) t).val = (G t).val := by
  subst j
  rfl

theorem sideMap_val (F : ClosedFaces C P d) (k : Fin C.core.count) (q : SideFace F k) (t : FaceDomain) :
    (sideMap F k q t).val = (F.map q.val t).val :=
  cast_face_val (C := C) q.property (F.map q.val) t

/-- The pointwise compression formula survives restriction to a side
and reindexing by that side's face labels. -/
theorem sideMap_open_formula {F : ClosedFaces C P d} (H : Coherence F) (k : Fin C.core.count)
    (q : SideFace F k) (t : FaceDomain) (ht : t ∈ positiveWeights) :
    ∃ h : X.projection (leafChart q.val t).val ∈ C.core.side k,
      (sideMap F k q t).val = (C.core.compress k ⟨X.projection (leafChart q.val t).val, h⟩).val := by
  have hm (j : Fin C.core.count) (h : F.label q.val = j)
      (s : X.projection (leafChart q.val t).val ∈ C.core.side (F.label q.val)) :
      ∃ s' : X.projection (leafChart q.val t).val ∈ C.core.side j,
        (C.core.compress (F.label q.val) ⟨_, s⟩).val = (C.core.compress j ⟨_, s'⟩).val := by
    subst j
    exact ⟨s, rfl⟩
  obtain ⟨h, he⟩ := H.compression q.val t ht
  obtain ⟨h', hh⟩ := hm k q.property h
  exact ⟨h', (sideMap_val F k q t).trans (he.trans hh)⟩

/-- Positive interiors identify their entire labelled face, even
against a point of a closed simplex. -/
theorem sideMap_eq_of_interior_contact {F : ClosedFaces C P d} (H : Coherence F) (k : Fin C.core.count)
    (q r : SideFace F k) (s t : FaceDomain) (hs : s ∈ positiveWeights)
    (he : sideMap F k q s = sideMap F k r t) :
    q = r ∧ s = t := by
  have h := (sideMap_val F k q s).symm.trans ((congrArg Subtype.val he).trans (sideMap_val F k r t))
  have hp := H.projection_eq q.val r.val s t h
  obtain ⟨hqr, hst⟩ := leaf_eq_of_projected_interior_contact
    ((leafChart_interior q.val s).mpr hs) (leafChart r.val t).property hp
  have hqr' : q = r := Subtype.ext hqr
  subst r
  exact ⟨rfl, (leafChart q.val).injective (Subtype.ext hst)⟩

theorem open_faces_disjoint {F : ClosedFaces C P d} (H : Coherence F) (k : Fin C.core.count)
    {m : ℕ} (E : Fin m ≃ SideFace F k) :
    Pairwise fun i j =>
      Disjoint (sideMap F k (E i) '' positiveWeights) (sideMap F k (E j) '' positiveWeights) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, _, he⟩
  exact hij (E.injective (sideMap_eq_of_interior_contact H k (E i) (E j) s t hs he.symm).1)

theorem open_face_avoids_closed_slot {F : ClosedFaces C P d} (H : Coherence F) (k : Fin C.core.count)
    {m : ℕ} (E : Fin m ≃ SideFace F k) (i : Fin m) (p : Slot m) :
    Disjoint (sideMap F k (E i) '' positiveWeights)
      (range (slotMap (fun j => sideMap F k (E j)) p)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, he⟩
  have ht := (sideMap_eq_of_interior_contact H k (E i) (E p.1) s
    (Convexity.StdSimplex.map (sideCorner p.2) t) hs he.symm).2
  rw [ht] at hs
  have h : 0 < (Convexity.StdSimplex.map (sideCorner p.2) t).weights (p.2 + 2) := hs _
  rw [side_weight_zero] at h
  exact (lt_irrefl 0) h

end Bolza.TorusTwoHoledCutCoherentFaces
