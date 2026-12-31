/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalFiniteDiskAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFamilyDiskIncidence

open Set Function
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalFiniteDiskInduction

variable {J A : Type} [TopologicalSpace A] {B : J → Type}
variable [∀ i, TopologicalSpace (B i)] {D : A ≃ₜ Disk} {E : ∀ i, B i ≃ₜ Disk}
variable [Fintype J] [∀ i, CompactSpace (B i)]

/-- Attaching the whole finite family preserves the base and each
patch. Distinct patches remain disjoint, and the base contacts
a patch exactly at its matching arc parameter. -/
theorem familyAttachment_incidence (P : DiskAttachingFamily D E) :
    Injective (familyBasePoint P) ∧ (∀ i, Injective (familyPatchPoint P i)) ∧
    (∀ i x y, familyBasePoint P x = familyPatchPoint P i y ↔
      ∃ t, x = P.baseArc i t ∧ y = P.patchArc i t) ∧
    Pairwise fun i j => Disjoint (range (familyPatchPoint P i)) (range (familyPatchPoint P j)) := by
  classical
  obtain ⟨O⟩ := exists_partialDiskCharts P Finset.univ
  let g : FamilyAttachment P → Disk :=
    Quot.lift (Sum.elim O.base (fun w => O.patch w.1 (Finset.mem_univ w.1) w.2)) (by
      rintro _ _ ⟨⟨i, t⟩, rfl, rfl⟩
      exact (O.cross i _ _ _).mpr ⟨t, rfl, rfl⟩)
  refine ⟨fun _ _ h => O.base_injective (congrArg g h),
    fun i _ _ h => O.patch_injective i (Finset.mem_univ i) (congrArg g h), ?_, ?_⟩
  · intro i x y
    constructor
    · intro h
      exact (O.cross i (Finset.mem_univ i) x y).mp (congrArg g h)
    · rintro ⟨t, rfl, rfl⟩
      exact Quot.sound ⟨(i, t), rfl, rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have he := congrArg g (hy.trans hx.symm)
    exact Set.disjoint_left.mp (O.disjoint i j (Finset.mem_univ i) (Finset.mem_univ j) hij)
      (mem_range_self x) ⟨y, he⟩

theorem familyAttachment_cover (P : DiskAttachingFamily D E) (x : FamilyAttachment P) :
    x ∈ range (familyBasePoint P) ∨ ∃ i, x ∈ range (familyPatchPoint P i) := by
  obtain ⟨u, rfl⟩ := Quot.exists_rep x
  rcases u with y | ⟨i, y⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨i, y, rfl⟩

end Bolza.CutMeshPlanarNormalFamilyDiskIncidence
