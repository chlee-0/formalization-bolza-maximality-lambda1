/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalDiskAttachmentFibre

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFiniteDiskCharts

open Set Metric Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

variable {J A : Type} [TopologicalSpace A] {B : J → Type}
variable [∀ i, TopologicalSpace (B i)]

/-- The data of an ordered gluing parameter on each of two rims. -/
structure DiskAttachingFamily (D : A ≃ₜ Disk) (E : ∀ i, B i ≃ₜ Disk) where
  baseArc : J → unitInterval → A
  patchArc : ∀ i, unitInterval → B i
  base_continuous : ∀ i, Continuous (baseArc i)
  patch_continuous : ∀ i, Continuous (patchArc i)
  base_injective : ∀ i, Injective (baseArc i)
  patch_injective : ∀ i, Injective (patchArc i)
  base_rim : ∀ i t, (D (baseArc i t)).val ∈ sphere (0 : Plane) 1
  patch_rim : ∀ i t, (E i (patchArc i t)).val ∈ sphere (0 : Plane) 1
  base_disjoint : Pairwise fun i j => Disjoint (range (baseArc i)) (range (baseArc j))

/-- Interior parameters of an attaching arc. Both endpoints survive on
the boundary of the resulting disk. -/
def openParameters : Set unitInterval := {t | t ≠ 0 ∧ t ≠ 1}

variable {D : A ≃ₜ Disk} {E : ∀ i, B i ≃ₜ Disk}

/-- A disk chart recorded by its restrictions to the base and to
each attached disk. The equations give the exact rim and gluing fibres. -/
structure PartialDiskCharts (P : DiskAttachingFamily D E) (S : Finset J) where
  base : A → Disk
  patch : ∀ i, i ∈ S → B i → Disk
  base_continuous : Continuous base
  patch_continuous : ∀ i hi, Continuous (patch i hi)
  base_injective : Injective base
  patch_injective : ∀ i hi, Injective (patch i hi)
  cross : ∀ i hi x y, base x = patch i hi y ↔
    ∃ t, x = P.baseArc i t ∧ y = P.patchArc i t
  disjoint : ∀ i j hi hj, i ≠ j → Disjoint (range (patch i hi)) (range (patch j hj))
  cover : ∀ z : Disk, z ∈ range base ∨ ∃ i hi, z ∈ range (patch i hi)
  base_rim : ∀ x, (base x).val ∈ sphere (0 : Plane) 1 ↔
    (D x).val ∈ sphere (0 : Plane) 1 ∧ ∀ i ∈ S, x ∉ P.baseArc i '' openParameters
  patch_rim : ∀ i hi y, (patch i hi y).val ∈ sphere (0 : Plane) 1 ↔
    (E i y).val ∈ sphere (0 : Plane) 1 ∧ y ∉ P.patchArc i '' openParameters

/-- The empty family has the original disk chart. -/
def emptyDiskCharts (P : DiskAttachingFamily D E) : PartialDiskCharts P ∅ where
  base := D
  patch := fun _ h => (Finset.notMem_empty _ h).elim
  base_continuous := D.continuous
  patch_continuous := fun _ h => (Finset.notMem_empty _ h).elim
  base_injective := D.injective
  patch_injective := fun _ h => (Finset.notMem_empty _ h).elim
  cross := fun _ h => (Finset.notMem_empty _ h).elim
  disjoint := fun _ _ h => (Finset.notMem_empty _ h).elim
  cover := fun z => Or.inl (D.surjective z)
  base_rim := fun x => ⟨fun hx => ⟨hx, fun _ h => (Finset.notMem_empty _ h).elim⟩, And.left⟩
  patch_rim := fun _ h => (Finset.notMem_empty _ h).elim

end Bolza.CutMeshPlanarNormalFiniteDiskCharts
