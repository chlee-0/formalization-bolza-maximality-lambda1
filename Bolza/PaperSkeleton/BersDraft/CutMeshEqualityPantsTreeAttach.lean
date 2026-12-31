/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPartialCut
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeAttach

open Set Topology CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsPartialCut CutMeshEqualityPantsArcAttachment

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {faces : Finset (Fin f)} {removed : Finset (Fin e)} {p q : Fin f} {i j : Fin 3}

abbrev attachFace (q : Fin f) (r : Faces faces) : Faces (insert q faces) :=
  ⟨r.val, Finset.mem_insert_of_mem r.property⟩

abbrev freshFace (q : Fin f) (faces : Finset (Fin f)) : Faces (insert q faces) :=
  ⟨q, Finset.mem_insert_self _ _⟩

abbrev TriangleAttachment (R : CellRealization K M) (removed : Finset (Fin e))
    (p : Faces faces) (i : Fin 3) (q : Fin f) (j : Fin 3) :=
  ArcAttachment (partialSide R removed p i) (sideParameter R q j)

abbrev AttachedCut (R : CellRealization K M) (faces : Finset (Fin f)) (removed : Finset (Fin e))
    (p q : Fin f) (i : Fin 3) :=
  PartialCut R (insert q faces) (insert (M.faceEdge p i) removed)

private theorem forget_injective (faces : Finset (Fin f)) :
    Function.Injective (forget (faces := faces)) := by
  rintro ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩ h
  change (⟨p, x⟩ : FacePoints f) = ⟨q, y⟩ at h
  have hface : p = q := congrArg (fun z : FacePoints f => z.1) h
  subst q
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rfl

private def splitTriangle (R : CellRealization K M) (hp : p ∈ faces)
    (q : Fin f) (i j : Fin 3) (removed : Finset (Fin e))
    (r : Faces (insert q faces)) (x : FaceDomain) : TriangleAttachment R removed ⟨p, hp⟩ i q j :=
  if hr : r.val ∈ faces then
    leftPoint _ _ (triangleIn R removed ⟨r.val, hr⟩ x)
  else
    rightPoint _ _ x

private theorem split_old (R : CellRealization K M) (hp : p ∈ faces) (r : Faces faces)
    (x : FaceDomain) :
    splitTriangle R hp q i j removed (attachFace q r) x =
      leftPoint _ _ (triangleIn R removed r x) := by
  simp [splitTriangle, r.property]

private theorem split_new (R : CellRealization K M) (hp : p ∈ faces) (hq : q ∉ faces)
    (x : FaceDomain) :
    splitTriangle R hp q i j removed (freshFace q faces) x = rightPoint _ _ x := by
  simp [splitTriangle, hq]

private theorem split_seam (R : CellRealization K M) (hp : p ∈ faces) (hq : q ∉ faces)
    (t : EdgeDomain) :
    splitTriangle R hp q i j removed (attachFace q ⟨p, hp⟩) (sideParameter R p i t) =
      splitTriangle R hp q i j removed (freshFace q faces) (sideParameter R q j t) := by
  rw [split_old, split_new R hp hq]
  exact Quot.sound ⟨t, rfl, rfl⟩

private theorem split_respects (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (x y : PartialPoints (insert q faces))
    (h : partialIdentification R (insert q faces) (insert (M.faceEdge p i) removed) x y) :
    splitTriangle R hp q i j removed x.1 x.2 = splitTriangle R hp q i j removed y.1 y.2 := by
  obtain ⟨r, s, t, hr, hrs, hx, hy⟩ := h
  rcases Finset.mem_insert.mp hr with hnew | hold
  · have hpq : p ≠ q := fun h => hq (h ▸ hp)
    have slots (u : Fin f × Fin 3) (hu : M.faceEdge u.1 u.2 = M.faceEdge p i) :
        u = (p, i) ∨ u = (q, j) := by
      have hm := (mem_edgeSlots M.faceEdge (M.faceEdge p i) u).mpr hu
      rw [slots_of_shared_edge hpq he] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have holdPoint (z : PartialPoints (insert q faces)) (hz : forget z = slotPoint R (p, i) t) :
        z = ⟨attachFace q ⟨p, hp⟩, sideParameter R p i t⟩ :=
      forget_injective _ hz
    have hnewPoint (z : PartialPoints (insert q faces)) (hz : forget z = slotPoint R (q, j) t) :
        z = ⟨freshFace q faces, sideParameter R q j t⟩ :=
      forget_injective _ hz
    rcases slots r hnew with rfl | rfl <;> rcases slots s (hrs.symm.trans hnew) with rfl | rfl
    · rw [holdPoint x hx, holdPoint y hy]
    · rw [holdPoint x hx, hnewPoint y hy]
      exact split_seam R hp hq t
    · rw [hnewPoint x hx, holdPoint y hy]
      exact (split_seam R hp hq t).symm
    · rw [hnewPoint x hx, hnewPoint y hy]
  · have hrOld := D.slot_mem_faces _ hold r ((mem_edgeSlots _ _ _).mpr rfl)
    have hsOld := D.slot_mem_faces _ hold s ((mem_edgeSlots _ _ _).mpr hrs.symm)
    have hx' : x = ⟨attachFace q ⟨r.1, hrOld⟩, sideParameter R r.1 r.2 t⟩ :=
      forget_injective _ hx
    have hy' : y = ⟨attachFace q ⟨s.1, hsOld⟩, sideParameter R s.1 s.2 t⟩ :=
      forget_injective _ hy
    rw [hx', hy']
    change splitTriangle R hp q i j removed (attachFace q _) _ =
      splitTriangle R hp q i j removed (attachFace q _) _
    rw [split_old, split_old]
    have hside : partialSide R removed ⟨r.1, hrOld⟩ r.2 t =
        partialSide R removed ⟨s.1, hsOld⟩ s.2 t := partialSide_eq R hold hrs t
    exact congrArg (leftPoint (partialSide R removed ⟨p, hp⟩ i) (sideParameter R q j)) hside

private def toAttachment (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j) :
    AttachedCut R faces removed p q i → TriangleAttachment R removed ⟨p, hp⟩ i q j :=
  Quot.lift (fun x => splitTriangle R hp q i j removed x.1 x.2) (split_respects R D hp hq he)

private def embedOld (R : CellRealization K M) (faces : Finset (Fin f)) (removed : Finset (Fin e))
    (p q : Fin f) (i : Fin 3) :
    PartialCut R faces removed → AttachedCut R faces removed p q i :=
  Quot.lift (fun x => triangleIn R _ (attachFace q x.1) x.2) (by
    intro x y h
    obtain ⟨r, s, t, hr, he, hx, hy⟩ := h
    exact Quot.sound ⟨r, s, t, Finset.mem_insert_of_mem hr, he, hx, hy⟩)

private def fromAttachment (R : CellRealization K M) (hp : p ∈ faces)
    (he : M.faceEdge p i = M.faceEdge q j) :
    TriangleAttachment R removed ⟨p, hp⟩ i q j → AttachedCut R faces removed p q i :=
  Quot.lift (Sum.elim (embedOld R faces removed p q i) (triangleIn R _ (freshFace q faces))) (by
    rintro x y ⟨t, rfl, rfl⟩
    exact partialSide_eq R (p := attachFace q ⟨p, hp⟩) (q := freshFace q faces)
      (i := i) (j := j) (Finset.mem_insert_self (M.faceEdge p i) removed) he t)

private theorem toAttachment_continuous (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j) :
    Continuous (toAttachment R D hp hq he) := by
  apply (continuous_partialCut_iff R _).mpr
  intro r
  change Continuous (splitTriangle R hp q i j removed r)
  let a := partialSide R removed ⟨p, hp⟩ i
  let b := sideParameter R q j
  by_cases hr : r.val ∈ faces
  · let l : Faces faces := ⟨r.val, hr⟩
    have hface : r = attachFace q l := Subtype.ext rfl
    have hs : splitTriangle R hp q i j removed (attachFace q l) =
        leftPoint a b ∘ triangleIn R removed l := funext (split_old R hp l)
    rw [hface, hs]
    have hleft : Continuous (leftPoint a b) := continuous_quot_mk.comp continuous_inl
    exact hleft.comp (triangleIn_continuous R removed l)
  · have hface : r = freshFace q faces := Subtype.ext ((Finset.mem_insert.mp r.property).resolve_right hr)
    have hs : splitTriangle R hp q i j removed (freshFace q faces) = rightPoint a b :=
      funext (split_new R hp hq)
    rw [hface, hs]
    exact continuous_quot_mk.comp continuous_inr

/-- Adding a face on a dual-tree edge gives the two-stage attachment along
the actual attaching parameters on that edge. -/
@[no_expose]
def treeAttachHomeomorph (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j) :
    AttachedCut R faces removed p q i ≃ₜ TriangleAttachment R removed ⟨p, hp⟩ i q j where
  toFun := toAttachment R D hp hq he
  invFun := fromAttachment R hp he
  left_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨r, x⟩
    change fromAttachment R hp he (splitTriangle R hp q i j removed r x) = _
    by_cases hr : r.val ∈ faces
    · simp only [splitTriangle, dif_pos hr] <;> rfl
    · have hq' : r.val = q := (Finset.mem_insert.mp r.property).resolve_right hr
      have h' : r = freshFace q faces := Subtype.ext hq'
      subst r
      rw [split_new R hp hq] <;> rfl
  right_inv := by
    intro z
    refine Quot.inductionOn z ?_
    rintro (l | x)
    · refine Quot.inductionOn l ?_
      rintro ⟨r, x⟩
      exact split_old R hp r x
    · exact split_new R hp hq x
  continuous_toFun := toAttachment_continuous R D hp hq he
  continuous_invFun := by
    unfold fromAttachment
    have hOld : Continuous (embedOld R faces removed p q i) := by
      apply (continuous_partialCut_iff R _).mpr
      intro r
      change Continuous (triangleIn R (insert (M.faceEdge p i) removed) (attachFace q r))
      exact triangleIn_continuous R _ (attachFace q r)
    exact continuous_quot_lift _ (hOld.sumElim
      (triangleIn_continuous R (insert (M.faceEdge p i) removed) (freshFace q faces)))

theorem treeAttachHomeomorph_old (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (r : Faces faces) (x : FaceDomain) :
    treeAttachHomeomorph R D hp hq he (triangleIn R _ (attachFace q r) x) =
      leftPoint _ _ (triangleIn R removed r x) :=
  split_old R hp r x

theorem treeAttachHomeomorph_new (R : CellRealization K M) (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (x : FaceDomain) :
    treeAttachHomeomorph R D hp hq he (triangleIn R _ (freshFace q faces) x) = rightPoint _ _ x :=
  split_new R hp hq x

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeAttach
