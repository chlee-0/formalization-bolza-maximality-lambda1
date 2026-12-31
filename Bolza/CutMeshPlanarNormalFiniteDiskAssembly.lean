/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalFiniteDiskInduction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFiniteDiskAssembly

open Set Metric Topology Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalFiniteDiskInduction

variable {J A : Type} [TopologicalSpace A] {B : J → Type}
variable [∀ i, TopologicalSpace (B i)] {D : A ≃ₜ Disk} {E : ∀ i, B i ≃ₜ Disk}

abbrev familyBaseArc (P : DiskAttachingFamily D E) (v : J × unitInterval) : A :=
  P.baseArc v.1 v.2

abbrev familyPatchArc (P : DiskAttachingFamily D E) (v : J × unitInterval) : Σ i, B i :=
  ⟨v.1, P.patchArc v.1 v.2⟩

abbrev FamilyAttachment (P : DiskAttachingFamily D E) :=
  ArcAttachment (familyBaseArc P) (familyPatchArc P)

abbrev familyBasePoint (P : DiskAttachingFamily D E) (x : A) : FamilyAttachment P :=
  leftPoint _ _ x

abbrev familyPatchPoint (P : DiskAttachingFamily D E) (i : J) (y : B i) : FamilyAttachment P :=
  rightPoint _ _ ⟨i, y⟩

variable [Fintype J] [DecidableEq J]

private def chartMap (P : DiskAttachingFamily D E)
    (O : PartialDiskCharts P Finset.univ) : A ⊕ (Σ i, B i) → Disk :=
  Sum.elim O.base (fun v => O.patch v.1 (Finset.mem_univ v.1) v.2)

private theorem chartMap_respects (P : DiskAttachingFamily D E)
    (O : PartialDiskCharts P Finset.univ) {x y : A ⊕ (Σ i, B i)}
    (h : attachRelation (familyBaseArc P) (familyPatchArc P) x y) :
    chartMap P O x = chartMap P O y := by
  obtain ⟨⟨i, t⟩, rfl, rfl⟩ := h
  exact (O.cross i _ _ _).mpr ⟨t, rfl, rfl⟩

private theorem chartMap_fibre (P : DiskAttachingFamily D E)
    (O : PartialDiskCharts P Finset.univ) (x y : A ⊕ (Σ i, B i))
    (h : chartMap P O x = chartMap P O y) :
    (Quot.mk _ x : FamilyAttachment P) = Quot.mk _ y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg (familyBasePoint P) (O.base_injective h)
    | inr y =>
      obtain ⟨i, y⟩ := y
      obtain ⟨t, rfl, rfl⟩ := (O.cross i _ x y).mp h
      exact Quot.sound ⟨(i, t), rfl, rfl⟩
  | inr x =>
    obtain ⟨i, x⟩ := x
    cases y with
    | inl y =>
      obtain ⟨t, rfl, rfl⟩ := (O.cross i _ y x).mp h.symm
      symm
      exact Quot.sound ⟨(i, t), rfl, rfl⟩
    | inr y =>
      obtain ⟨j, y⟩ := y
      by_cases he : i = j
      · subst j
        exact congrArg (familyPatchPoint P i) (O.patch_injective i _ h)
      · exact (Set.disjoint_left.mp (O.disjoint i j _ _ he)
          (mem_range_self x) ⟨y, h.symm⟩).elim

private theorem chartMap_surjective (P : DiskAttachingFamily D E)
    (O : PartialDiskCharts P Finset.univ) : Surjective (chartMap P O) := by
  intro z
  rcases O.cover z with ⟨x, hx⟩ | ⟨i, hi, y, hy⟩
  · exact ⟨Sum.inl x, hx⟩
  · exact ⟨Sum.inr ⟨i, y⟩, hy⟩

variable [CompactSpace A] [∀ i, CompactSpace (B i)]

/-- Glue finitely many disks along a disjoint family of base rim arcs.
The one quotient chart records the surviving rim on every summand. -/
theorem exists_familyAttachment_disk (P : DiskAttachingFamily D E) :
    ∃ H : FamilyAttachment P ≃ₜ Disk,
      (∀ x, (H (familyBasePoint P x)).val ∈ sphere (0 : Plane) 1 ↔
        (D x).val ∈ sphere (0 : Plane) 1 ∧ ∀ i, x ∉ P.baseArc i '' openParameters) ∧
      (∀ i y, (H (familyPatchPoint P i y)).val ∈ sphere (0 : Plane) 1 ↔
        (E i y).val ∈ sphere (0 : Plane) 1 ∧ y ∉ P.patchArc i '' openParameters) := by
  obtain ⟨O⟩ := exists_partialDiskCharts P Finset.univ
  let Jmap : FamilyAttachment P → Disk := Quot.lift (chartMap P O) (fun _ _ => chartMap_respects P O)
  have hp : Continuous (fun v : Σ i, B i => O.patch v.1 (Finset.mem_univ v.1) v.2) := by
    apply continuous_sigma_iff.mpr
    intro i
    change Continuous (O.patch i (Finset.mem_univ i))
    exact O.patch_continuous i (Finset.mem_univ i)
  have hc : Continuous Jmap := continuous_quot_lift _ (O.base_continuous.sumElim hp)
  have hi : Injective Jmap := by
    intro x y h
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    exact chartMap_fibre P O a b h
  have hs : Surjective Jmap := by
    intro z
    obtain ⟨v, hv⟩ := chartMap_surjective P O z
    exact ⟨Quot.mk _ v, hv⟩
  let H := (Equiv.ofBijective Jmap ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap
  refine ⟨H, ?_, fun i y => O.patch_rim i _ y⟩
  intro x
  exact (O.base_rim x).trans ⟨fun ⟨hx, h⟩ => ⟨hx, fun i => h i (Finset.mem_univ i)⟩,
    fun ⟨hx, h⟩ => ⟨hx, fun i _ => h i⟩⟩

end Bolza.CutMeshPlanarNormalFiniteDiskAssembly
