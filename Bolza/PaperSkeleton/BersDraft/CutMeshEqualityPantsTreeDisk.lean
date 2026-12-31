/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeAttach
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRootDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachmentRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRemainingArcs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeDisk

open Set Metric Topology Function Convexity
open ThinPartFermi (Plane)
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsPartialCut CutMeshEqualityPantsTreeAttach
open CutMeshEqualityPantsRootDisk CutMeshEqualityPantsUnsewnSlots CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsAttachmentRim
open CutMeshEqualityPantsMarkedDiskAttach CutMeshEqualityPantsRemainingArcs

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}
variable {faces : Finset (Fin f)} {removed : Finset (Fin e)}

abbrev Unsewn (M : SurfaceMesh v e f b) (faces : Finset (Fin f)) (removed : Finset (Fin e)) :=
  {l : Faces faces × Fin 3 // M.faceEdge l.1.val l.2 ∉ removed}

structure MarkedCut (R : CellRealization K M) (faces : Finset (Fin f)) (removed : Finset (Fin e)) where
  chart : PartialCut R faces removed ≃ₜ Disk
  triangle_injective : ∀ p : Faces faces, Injective (triangleIn R removed p)
  rim : ∀ z : PartialCut R faces removed,
    (chart z).val ∈ sphere (0 : Plane) 1 ↔
      ∃ l : Unsewn M faces removed, ∃ t : EdgeDomain,
        partialSide R removed l.val.1 l.val.2 t = z

private theorem simplex_rim (R : CellRealization K M) (p : Fin f) :
    ∃ g : FaceDomain ≃ₜ Disk, ∀ x : FaceDomain,
      (g x).val ∈ sphere (0 : Plane) 1 ↔
        ∃ j t, sideParameter R p j t = x := by
  obtain ⟨g, hg⟩ := exists_root_disk
  refine ⟨g, fun x => (hg x).trans ?_⟩
  constructor
  · rintro ⟨j, t, rfl⟩
    exact ⟨j, R.edgeParameter p j t, by simp [sideParameter]⟩
  · rintro ⟨j, t, rfl⟩
    exact ⟨j, (R.edgeParameter p j).symm t, rfl⟩

private theorem markedRoot (R : CellRealization K M) (p : Fin f) :
    Nonempty (MarkedCut R {p} ∅) := by
  obtain ⟨g, hg⟩ := simplex_rim R p
  let F := rootHomeomorph R p
  refine ⟨⟨F.trans g, fun q x y h => ?_, fun z => ?_⟩⟩
  · simpa only [F, rootHomeomorph_triangleIn] using congrArg F h
  · change (g (F z)).val ∈ sphere (0 : Plane) 1 ↔ _
    rw [hg]
    constructor
    · rintro ⟨j, t, ht⟩
      refine ⟨⟨(⟨p, Finset.mem_singleton_self p⟩, j), Finset.notMem_empty _⟩, t, F.injective ?_⟩
      exact ht
    · rintro ⟨⟨⟨⟨q, hq⟩, j⟩, _⟩, t, rfl⟩
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨j, t, rfl⟩

private theorem pair_subtype_ext {p q : Unsewn M faces removed}
    (h : (p.val.1.val, p.val.2) = (q.val.1.val, q.val.2)) : p = q := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun s : Fin f × Fin 3 => s.1) h)
  · exact congrArg (fun s : Fin f × Fin 3 => s.2) h

private theorem markedAttach (R : CellRealization K M) (D : DualTree M faces removed)
    (d : MarkedCut R faces removed) {p q : Fin f} {i j : Fin 3}
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (ha : M.faceEdge p i ∉ removed) :
    Nonempty (MarkedCut R (insert q faces) (insert (M.faceEdge p i) removed)) := by
  obtain ⟨g, hg⟩ := simplex_rim R q
  let join : Unsewn M faces removed := ⟨(⟨p, hp⟩, i), ha⟩
  let left (l : Unsewn M faces removed) : unitInterval → PartialCut R faces removed :=
    partialSide R removed l.val.1 l.val.2 ∘ edgeInterval.symm
  let right (l : Fin 3) : unitInterval → FaceDomain :=
    sideParameter R q l ∘ edgeInterval.symm
  have cl (l : Unsewn M faces removed) : Continuous (left l) :=
    (partialSide_continuous R removed l.val.1 l.val.2).comp edgeInterval.symm.continuous
  have cr (l : Fin 3) : Continuous (right l) :=
    (sideParameter_continuous R q l).comp edgeInterval.symm.continuous
  have hl (l : Unsewn M faces removed) (t : unitInterval) :=
    (d.rim (left l t)).mpr ⟨l, edgeInterval.symm t, rfl⟩
  have hr (l : Fin 3) (t : unitInterval) := (hg (right l t)).mpr ⟨l, edgeInterval.symm t, rfl⟩
  let a := rimPath d.chart (left join) (cl join) (hl join)
  let b := rimPath g (right j) (cr j) (hr j)
  have ia : Injective a := rimLift_injective _ _ _ ((d.triangle_injective _).comp
    ((sideParameter_injective R p i).comp edgeInterval.symm.injective))
  have ib : Injective b := rimLift_injective _ _ _ ((sideParameter_injective R q j).comp
    edgeInterval.symm.injective)
  have hal (t : EdgeDomain) : partialSide R removed ⟨p, hp⟩ i t =
      markedPoint d.chart a (edgeInterval t) := by
    have h := markedPoint_rimPath d.chart (left join) (cl join) (hl join) (edgeInterval t)
    change markedPoint d.chart a (edgeInterval t) =
      partialSide R removed ⟨p, hp⟩ i (edgeInterval.symm (edgeInterval t)) at h
    simpa only [edgeInterval.symm_apply_apply] using h.symm
  have har (t : EdgeDomain) : sideParameter R q j t = markedPoint g b (edgeInterval t) := by
    simp only [b, markedPoint_rimPath, right, comp_apply, edgeInterval.symm_apply_apply]
  obtain ⟨H, r, s, ir, is, hcovl, hmeetl, hcovr, hmeetr, il, ir', hHl, hHr⟩ :=
    exists_attachment_exact_rim edgeInterval d.chart g a b ia ib _ _ hal har
  have coverl (z : PartialCut R faces removed) (hz : (d.chart z).val ∈ sphere (0 : Plane) 1) :
      ∃ l t, left l t = z := by
    obtain ⟨l, t, ht⟩ := (d.rim z).mp hz
    exact ⟨l, edgeInterval t, by simpa only [left, comp_apply, edgeInterval.symm_apply_apply] using ht⟩
  have coverr (z : FaceDomain) (hz : (g z).val ∈ sphere (0 : Plane) 1) : ∃ l t, right l t = z := by
    obtain ⟨l, t, ht⟩ := (hg z).mp hz
    exact ⟨l, edgeInterval t, by simpa only [right, comp_apply, edgeInterval.symm_apply_apply] using ht⟩
  have disjl (l : Unsewn M faces removed) (hne : l ≠ join)
      (s t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : left l s ≠ left join t := by
    intro h
    exact hne (pair_subtype_ext (unsewn_open_slot_disjoint R join.val.1 l.val.1 i l.val.2
      (edgeInterval.symm t) (edgeInterval.symm s) ha (reparameterized_interior R p i ht₀ ht₁) h.symm).symm)
  have disjr (l : Fin 3) (hne : l ≠ j)
      (s t : unitInterval) (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) : right l s ≠ right j t := by
    intro h
    exact hne (side_of_open_side (reparameterized_interior R q j ht₀ ht₁) h.symm).symm
  let F := treeAttachHomeomorph R D hp hq he
  let E := F.trans H
  let L := leftPoint (partialSide R removed ⟨p, hp⟩ i) (sideParameter R q j)
  let P := rightPoint (partialSide R removed ⟨p, hp⟩ i) (sideParameter R q j)
  have old (x : Faces faces) (u : FaceDomain) :
      F (triangleIn R _ (attachFace q x) u) = L (triangleIn R removed x u) :=
    treeAttachHomeomorph_old R D hp hq he x u
  have fresh (u : FaceDomain) :
      F (triangleIn R _ (freshFace q faces) u) = P u :=
    treeAttachHomeomorph_new R D hp hq he u
  have lRim (z : PartialCut R faces removed) :
      (H (L z)).val ∈ sphere (0 : Plane) 1 ↔
        ∃ l : Unsewn M faces removed, l ≠ join ∧ ∃ t, left l t = z :=
    (hHl z).trans (complementary_range d.chart left cl hl coverl join disjl r ir hcovl hmeetl z)
  have rRim (z : FaceDomain) :
      (H (P z)).val ∈ sphere (0 : Plane) 1 ↔ ∃ l : Fin 3, l ≠ j ∧ ∃ t, right l t = z :=
    (hHr z).trans (complementary_range g right cr hr coverr j disjr s is hcovr hmeetr z)
  have extend (x : Faces (insert q faces)) : x = freshFace q faces ∨ ∃ y : Faces faces, x = attachFace q y := by
    rcases Finset.mem_insert.mp x.property with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
  refine ⟨⟨E, ?_, ?_⟩⟩
  · intro x u v huv
    have hann := congrArg F huv
    rcases extend x with rfl | ⟨y, rfl⟩
    · rw [fresh, fresh] at hann
      exact ir' hann
    · rw [old, old] at hann
      exact d.triangle_injective y (il hann)
  · intro z
    obtain ⟨⟨x, u⟩, rfl⟩ := Quot.exists_rep z
    change (H (F (triangleIn R _ x u))).val ∈ sphere (0 : Plane) 1 ↔ _
    constructor
    · intro hz
      rcases extend x with rfl | ⟨y, rfl⟩
      · rw [fresh, rRim] at hz
        obtain ⟨l, hl', t, ht⟩ := hz
        have hn := fun h => hl' ((CutMeshEqualityPantsAttachSlots.new_slot_sewn_iff D hp hq he l).mp h)
        exact ⟨⟨(freshFace q faces, l), hn⟩, edgeInterval.symm t,
          congrArg (triangleIn R _ (freshFace q faces)) ht⟩
      · rw [old, lRim] at hz
        obtain ⟨l, hl', t, ht⟩ := hz
        have hn : M.faceEdge l.val.1.val l.val.2 ∉ insert (M.faceEdge p i) removed := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hl' (pair_subtype_ext
              ((CutMeshEqualityPantsAttachSlots.old_joining_slot_iff hp hq he l.val.1.property l.val.2).mp h))
          · exact l.property h
        refine ⟨⟨(attachFace q l.val.1, l.val.2), hn⟩, edgeInterval.symm t, F.injective ?_⟩
        change F (triangleIn R _ (attachFace q l.val.1) _) = F (triangleIn R _ (attachFace q y) u)
        rw [old, old]
        exact congrArg L ht
    · rintro ⟨⟨⟨v, l⟩, hv⟩, t, ht⟩
      change triangleIn R _ v (sideParameter R v.val l t) = triangleIn R _ x u at ht
      rw [← ht]
      rcases extend v with rfl | ⟨y, rfl⟩
      · rw [fresh, rRim]
        exact ⟨l, fun he' => hv ((CutMeshEqualityPantsAttachSlots.new_slot_sewn_iff D hp hq he l).mpr he'),
          edgeInterval t, by simp [right]⟩
      · rw [old, lRim]
        let w : Unsewn M faces removed := ⟨(y, l), fun h => hv (Finset.mem_insert_of_mem h)⟩
        refine ⟨w, ?_, edgeInterval t, by simp [left, w, partialSide]⟩
        intro hw
        apply hv
        have eq : M.faceEdge y.val l = M.faceEdge p i :=
          congrArg (fun z : Unsewn M faces removed => M.faceEdge z.val.1.val z.val.2) hw
        exact Finset.mem_insert.mpr (Or.inl eq)

theorem exists_markedCut (R : CellRealization K M) (D : DualTree M faces removed) :
    Nonempty (MarkedCut R faces removed) := by
  induction D with
  | root p => exact markedRoot R p
  | attach _ _ D hp hq he ha ih =>
    obtain ⟨d⟩ := ih
    exact markedAttach R D d hp hq he ha

/-- The quotient by the actual dual-tree side pairs is a closed disk.
Its rim consists exactly of the slots whose labels were left unsewn. -/
theorem exists_treeCut_disk (R : CellRealization K M) (D : DualTree M Finset.univ removed) :
    ∃ E : TreeCut R removed ≃ₜ Disk, ∀ z : TreeCut R removed,
      (E z).val ∈ sphere (0 : Plane) 1 ↔
        ∃ (p : Fin f × Fin 3), M.faceEdge p.1 p.2 ∉ removed ∧
          ∃ t : EdgeDomain, cutSide R removed p t = z := by
  obtain ⟨d⟩ := exists_markedCut R D
  let F := allFacesHomeomorph R removed
  refine ⟨F.symm.trans d.chart, fun z => (d.rim (F.symm z)).trans ?_⟩
  constructor
  · rintro ⟨l, t, ht⟩
    exact ⟨(l.val.1.val, l.val.2), l.property, t,
      (allFacesHomeomorph_side R removed (l.val.1.val, l.val.2) t).symm.trans
        ((congrArg F ht).trans (F.apply_symm_apply z))⟩
  · rintro ⟨⟨p, j⟩, hp, t, ht⟩
    exact ⟨⟨(⟨p, Finset.mem_univ _⟩, j), hp⟩, t, F.injective
      ((allFacesHomeomorph_side R removed (p, j) t).trans (ht.trans (F.apply_symm_apply z).symm))⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeDisk
