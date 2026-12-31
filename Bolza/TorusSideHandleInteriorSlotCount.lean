/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedSlotSeparation
public import Bolza.TorusSideHandleIndexedEdgeCover
public import Bolza.TorusSideHandleOpenEdgeIncidence
import Bolza.TorusSideHandleDevelopedSlotCounts
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleInteriorSlotCount

open Set Filter Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open ThinPartFanTriangles ThinPartTriangleSquare
open ThinPartTriangleDirections (determinant_vertices)
open TorusTwoHoledCutIndexedCore
open TorusSideHandleAffineCompression TorusSideHandleClosedReadout TorusSideHandleClosedCorners
open TorusSideHandleAffineSlots TorusSideHandleClosedLabels TorusSideHandleClosedIncidence
open TorusSideHandleSlotDevelopment TorusSideHandleOpenEdgeIncidence TorusSideHandleDevelopedPatchChart
open TorusSideHandleIndexedSlotDevelopment TorusSideHandleIndexedSlotSeparation
open TorusSideHandleIndexedEdgeCover TorusSideHandleClosedTriangleDevelopment TorusSideHandleDevelopedSlotCounts
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c} {D : Core A}
variable {k : Fin D.count} {f : ℕ}

private theorem mark_on_developed_triangle (P : TrianglePatch X) (i : Fin 3)
    (B : C(EdgeDomain, ℍ)) (E : EdgeDomain ≃ₜ EdgeDomain) (g : X.group)
    (h : ∀ t, (g : ℍ ≃ᵢ ℍ) (nativeSlot P i t) = B (E t)) (s : EdgeDomain) :
    B s ∈ (g : ℍ ≃ᵢ ℍ) '' triangle P.x P.p P.q := by
  let t := E.symm s
  refine ⟨nativeSlot P i t, patchParam_mem_triangle P (StdSimplex.map (sideCorner i) t), ?_⟩
  exact (h t).trans (congrArg (fun u : EdgeDomain => B u) (E.apply_symm_apply s))

/-- The interior edge of the actual indexed faces has two slots. Its
developed neighborhood comes from the closed face cover and the
recorded inverse readout of the compact piece. -/
theorem indexed_interior_slot_count (G : Fin f → C(FaceDomain, D.piece k))
    (hi : ∀ q, Function.Injective (G q)) (P : Fin f → TrianglePatch X)
    (F : C((D.piece k), X.carrier)) (hF : ExtendsInverseCompression D k F)
    (hface : ∀ q, AffineFaceCompression D k (P q) (G q)) (hcover : (⋃ q, range (G q)) = univ)
    (hff : Pairwise fun q r => Disjoint (G q '' positiveWeights) (G r '' positiveWeights))
    (hvert : ∀ p r, cornerPoint G p ∉ openSlot G r)
    (hfs : ∀ q p, Disjoint (G q '' positiveWeights) (range (slotMap G p)))
    (hss : ∀ p r, (openSlot G p ∩ openSlot G r).Nonempty → openSlot G p = openSlot G r)
    (a : Fin (Nat.card (EdgeLabel G))) {s : EdgeDomain} (hs : s ∈ positiveWeights)
    (hm : (edgeMap G a s).val ∈ interior (D.piece k)) :
    Nat.card (↥(edgeSlots (faceEdge G) a)) = 2 := by
  classical
  let B := liftedEdge G P a
  obtain ⟨hB, hopen, hdevelop⟩ := exists_indexed_slot_developments G hi P F hF hface a
  let I := ↥(edgeSlots (faceEdge G) a)
  choose S hS using fun p : I => hdevelop p.val p.property
  let x := B (StdSimplex.single 0)
  let y := B (StdSimplex.single 1)
  let w := B s
  let v : interior (D.piece k) := ⟨(edgeMap G a s).val, hm⟩
  let z := (D.compress k).symm v
  have hz : X.projection w = z.val := (hB s).trans (hF v)
  have hw : X.projection w ∈ D.side k := hz.symm ▸ z.property
  have hpoint : compressedPoint D k ⟨X.projection w, hw⟩ = edgeMap G a s := by
    have he : (⟨X.projection w, hw⟩ : D.side k) = z := Subtype.ext hz
    apply Subtype.ext
    exact congrArg (fun y : interior (D.piece k) => y.val)
      ((congrArg (D.compress k) he).trans ((D.compress k).apply_symm_apply v))
  let Q := {q : Fin f // compressedPoint D k ⟨X.projection w, hw⟩ ∈ range (G q)}
  have hslot (q : Q) : ∃ i, (q.val, i) ∈ edgeSlots (faceEdge G) a := by
    apply (mem_face_range_iff_incident_slot G a hs hvert hfs hss q.val).mp
    rw [← hpoint]
    exact q.property
  let p (q : Q) : I := ⟨(q.val, (hslot q).choose), (hslot q).choose_spec⟩
  have hmark (q : Q) :
      w ∈ ((S (p q)).motion : ℍ ≃ᵢ ℍ) '' triangle (P q.val).x (P q.val).p (P q.val).q :=
    mark_on_developed_triangle (P q.val) (p q).val.2 B _ (S (p q)).motion (hS (p q)) s
  have hdev := indexed_interior_developments_cover G P F hF hface hcover w hw
    (fun q : Q => (S (p q)).motion) hmark
  have hne : x ≠ y := by
    let r := edgeRepresentative G a
    have hr := (mem_edgeSlots_iff_openSlot G a r).mpr (openSlot_edgeRepresentative G a)
    have hd := ((S ⟨r, hr⟩).sign_from_edge (patchCorner_nondegenerate (P r.1))).1
    exact (determinant_vertices _ _ _ hd).1
  have hdet (i : I) : determinant x y (S i).apex ≠ 0 :=
    ((S i).sign_from_edge (patchCorner_nondegenerate (P i.val.1))).1
  have hd : Pairwise fun i j : I =>
      Disjoint (interior (triangle x y (S i).apex)) (interior (triangle x y (S j).apex)) :=
    fun i j hn => disjoint_indexed_slot_interiors P (disjoint_patches_of_open_faces G P hface hff)
      (p := i.val) (q := j.val) (fun he => hn (Subtype.ext he)) (S i) (S j)
  apply developed_interior_slot_count hne (hopen s hs) (fun i : I => (S i).apex) hdet hd
  apply Filter.mem_of_superset hdev
  intro u hu
  obtain ⟨q, hq⟩ := mem_iUnion.mp hu
  refine mem_iUnion.mpr ⟨p q, ?_⟩
  rw [← slot_closed_triangle_eq (S (p q)) (patchCorner_nondegenerate (P q.val)), triangle_patchCorners]
  exact hq

end Bolza.TorusSideHandleInteriorSlotCount
