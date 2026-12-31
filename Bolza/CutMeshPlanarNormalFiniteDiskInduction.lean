/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalFiniteDiskCharts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFiniteDiskInduction

open Set Metric Topology Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open CutMeshPlanarNormalDiskAttachmentFibre CutMeshPlanarNormalDiskAttachmentRim
open CutMeshPlanarNormalFiniteDiskCharts

variable {J A : Type} [TopologicalSpace A] {B : J → Type}
variable [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)]
variable {D : A ≃ₜ Disk} {E : ∀ i, B i ≃ₜ Disk}

/-- Add one new disk. The remaining attachment arcs stay on the rim
because their original base ranges were disjoint. -/
theorem exists_insertDiskCharts [DecidableEq J]
    (P : DiskAttachingFamily D E) {S : Finset J} {k : J} (hk : k ∉ S)
    (O : PartialDiskCharts P S) : Nonempty (PartialDiskCharts P (insert k S)) := by
  let a := O.base ∘ P.baseArc k
  let b := P.patchArc k
  have hA (t : unitInterval) : (a t).val ∈ sphere (0 : Plane) 1 := by
    apply (O.base_rim (P.baseArc k t)).mpr
    refine ⟨P.base_rim k t, ?_⟩
    rintro j hj ⟨u, _, he⟩
    exact Set.disjoint_left.mp (P.base_disjoint (fun h : k = j => hk (h.symm ▸ hj)))
      (mem_range_self t) ⟨u, he⟩
  obtain ⟨H, hLi, hRi, hLr, hRr⟩ := exists_disk_attachment_remove_open_rim
    (Homeomorph.refl Disk) (E k) a b (O.base_continuous.comp (P.base_continuous k))
    (P.patch_continuous k) (O.base_injective.comp (P.base_injective k))
    (P.patch_injective k) hA (P.patch_rim k)
  let L := H ∘ leftPoint a b
  let R := H ∘ rightPoint a b
  have hL : Injective L := H.injective.comp hLi
  have hR : Injective R := H.injective.comp hRi
  have hLc : Continuous L := H.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have hRc : Continuous R := H.continuous.comp (continuous_quot_mk.comp continuous_inr)
  have hLR (x : Disk) (y : B k) : L x = R y ↔ ∃ t, x = a t ∧ y = b t :=
    H.injective.eq_iff.trans (arcAttachment_cross_iff a b (P.patch_injective k) x y)
  have hAvoid (j : J) (hj : j ∈ S) (y : B j) (t : unitInterval) :
      O.patch j hj y ≠ a t := by
    intro h
    obtain ⟨u, hu, _⟩ := (O.cross j hj (P.baseArc k t) y).mp h.symm
    exact Set.disjoint_left.mp (P.base_disjoint (fun he : k = j => hk (he.symm ▸ hj)))
      (mem_range_self t) ⟨u, hu.symm⟩
  let piece (j : J) (hj : j ∈ insert k S) (y : B j) : Disk :=
    if h : j = k then R (cast (congrArg B h) y)
    else L (O.patch j ((Finset.mem_insert.mp hj).resolve_left h) y)
  have hnew (hj : k ∈ insert k S) : piece k hj = R := by
    funext y
    simp [piece]
  have hold (j : J) (hj : j ∈ insert k S) (hne : j ≠ k) :
      piece j hj = L ∘ O.patch j ((Finset.mem_insert.mp hj).resolve_left hne) := by
    funext y
    simp [piece, hne]
  refine ⟨{
    base := L ∘ O.base
    patch := piece
    base_continuous := hLc.comp O.base_continuous
    patch_continuous := ?_
    base_injective := hL.comp O.base_injective
    patch_injective := ?_
    cross := ?_
    disjoint := ?_
    cover := ?_
    base_rim := ?_
    patch_rim := ?_ }⟩
  · intro j hj
    by_cases h : j = k
    · subst j
      rw [hnew hj]
      exact hRc
    · rw [hold j hj h]
      exact hLc.comp (O.patch_continuous j _)
  · intro j hj
    by_cases h : j = k
    · subst j
      rw [hnew hj]
      exact hR
    · rw [hold j hj h]
      exact hL.comp (O.patch_injective j _)
  · intro j hj x y
    by_cases h : j = k
    · subst j
      rw [hnew hj]
      exact (hLR (O.base x) y).trans ⟨
        fun ⟨t, ht, hy⟩ => ⟨t, O.base_injective ht, hy⟩,
        fun ⟨t, ht, hy⟩ => ⟨t, congrArg O.base ht, hy⟩⟩
    · rw [hold j hj h]
      exact hL.eq_iff.trans (O.cross j _ x y)
  · intro i j hi hj hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have he := hx.trans hy.symm
    by_cases hik : i = k
    · subst i
      have hjk : j ≠ k := Ne.symm hij
      rw [hnew hi, hold j hj hjk] at he
      obtain ⟨t, ht, _⟩ := (hLR (O.patch j _ y) x).mp he.symm
      exact hAvoid j _ y t ht
    · by_cases hjk : j = k
      · subst j
        rw [hold i hi hik, hnew hj] at he
        obtain ⟨t, ht, _⟩ := (hLR (O.patch i _ x) y).mp he
        exact hAvoid i _ x t ht
      · rw [hold i hi hik, hold j hj hjk] at he
        exact Set.disjoint_left.mp (O.disjoint i j _ _ hij)
          (mem_range_self x) ⟨y, (hL he).symm⟩
  · intro z
    obtain ⟨w, rfl⟩ := H.surjective z
    obtain ⟨v, rfl⟩ := Quot.exists_rep w
    cases v with
    | inl x =>
      rcases O.cover x with ⟨y, rfl⟩ | ⟨j, hj, y, rfl⟩
      · exact Or.inl (mem_range_self y)
      · have h : j ≠ k := fun e => hk (e ▸ hj)
        have hj' : j ∈ insert k S := Finset.mem_insert_of_mem hj
        exact Or.inr ⟨j, hj', y, congrFun (hold j hj' h) y⟩
    | inr y =>
      have hk' : k ∈ insert k S := Finset.mem_insert_self k S
      exact Or.inr ⟨k, hk', y, congrFun (hnew hk') y⟩
  · intro x
    change (L (O.base x)).val ∈ sphere (0 : Plane) 1 ↔ _
    have hArc : O.base x ∉ a '' openParameters ↔ x ∉ P.baseArc k '' openParameters := by
      constructor
      · rintro h ⟨t, ht, he⟩
        exact h ⟨t, ht, congrArg O.base he⟩
      · rintro h ⟨t, ht, he⟩
        exact h ⟨t, ht, O.base_injective he⟩
    rw [show (L (O.base x)).val ∈ sphere (0 : Plane) 1 ↔
      (O.base x).val ∈ sphere (0 : Plane) 1 ∧ O.base x ∉ a '' openParameters from hLr _,
      O.base_rim, hArc]
    constructor
    · rintro ⟨⟨hx, hs⟩, hxk⟩
      refine ⟨hx, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hxk
      · exact hs j hj
    · rintro ⟨hx, hs⟩
      exact ⟨⟨hx, fun j hj => hs j (Finset.mem_insert_of_mem hj)⟩, hs k (Finset.mem_insert_self k S)⟩
  · intro j hj y
    by_cases h : j = k
    · subst j
      rw [hnew hj]
      exact hRr y
    · rw [hold j hj h]
      let hj' := (Finset.mem_insert.mp hj).resolve_left h
      have hnot : O.patch j hj' y ∉ a '' openParameters := by
        rintro ⟨t, _, he⟩
        exact hAvoid j hj' y t he.symm
      exact (hLr (O.patch j hj' y)).trans
        ⟨fun hh => (O.patch_rim j hj' y).mp hh.1, fun hh => ⟨(O.patch_rim j hj' y).mpr hh, hnot⟩⟩

theorem exists_partialDiskCharts (P : DiskAttachingFamily D E) (S : Finset J) :
    Nonempty (PartialDiskCharts P S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨emptyDiskCharts P⟩
  | insert k S hk ih =>
    obtain ⟨O⟩ := ih
    exact exists_insertDiskCharts P hk O

end Bolza.CutMeshPlanarNormalFiniteDiskInduction
