/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
import all Bolza.ThetaFamily.DoubleAtlasClosedSewing
import Mathlib.Topology.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells

open Set Metric Topology
open ThetaFamily.DoubleAtlasClosedSewing

abbrev Disk := ↥(closedBall (0 : ℂ) 1)
abbrev Rim := ↥(sphere (0 : ℂ) 1)

def rim (z : Rim) : Disk :=
  ⟨z.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.property).le⟩

/-- Two embedded disks with a common parametrization of their boundary circle. -/
structure TwoCellSewing (Z : Type*) [TopologicalSpace Z] where
  left : Disk → Z
  right : Disk → Z
  left_closed : IsClosedEmbedding left
  right_closed : IsClosedEmbedding right
  cover : range left ∪ range right = univ
  cross_fiber : ∀ x y, left x = right y ↔ ∃ z : Rim, x = rim z ∧ y = rim z

private def diskPoint : Disk ⊕ Disk → Disk := Sum.elim id id
private def diskBank : Disk ⊕ Disk → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- The only nontrivial sewing pairs are the two copies of a rim point. -/
@[no_expose] def sewingSetoid : Setoid (Disk ⊕ Disk) where
  r x y := diskPoint x = diskPoint y ∧
    (diskBank x = diskBank y ∨ (diskPoint x).val ∈ sphere (0 : ℂ) 1)
  iseqv := by
    refine ⟨fun _ => ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rintro x y ⟨h, hb | hr⟩
      · exact ⟨h.symm, Or.inl hb.symm⟩
      · exact ⟨h.symm, Or.inr (h ▸ hr)⟩
    · rintro x y z ⟨hxy, hab | hr⟩ ⟨hyz, hbc | hs⟩
      · exact ⟨hxy.trans hyz, Or.inl (hab.trans hbc)⟩
      · exact ⟨hxy.trans hyz, Or.inr (hxy.symm ▸ hs)⟩
      · exact ⟨hxy.trans hyz, Or.inr hr⟩
      · exact ⟨hxy.trans hyz, Or.inr hr⟩

abbrev SewnDisks := Quotient sewingSetoid

def sewnPoint (x : Disk ⊕ Disk) : SewnDisks := Quotient.mk sewingSetoid x

private theorem sewnPoint_quotient : IsQuotientMap sewnPoint :=
  isQuotientMap_quotient_mk'

private theorem same_bank_fiber {Z : Type*} [TopologicalSpace Z]
    (C : TwoCellSewing Z) (x y : Disk) :
    (C.left x = C.left y ↔ sewnPoint (Sum.inl x) = sewnPoint (Sum.inl y)) ∧
    (C.right x = C.right y ↔ sewnPoint (Sum.inr x) = sewnPoint (Sum.inr y)) := by
  constructor
  · simp only [C.left_closed.injective.eq_iff, sewnPoint, Quotient.eq]
    change x = y ↔ x = y ∧ (false = false ∨ x.val ∈ sphere (0 : ℂ) 1)
    exact ⟨fun h => ⟨h, Or.inl rfl⟩, And.left⟩
  · simp only [C.right_closed.injective.eq_iff, sewnPoint, Quotient.eq]
    change x = y ↔ x = y ∧ (true = true ∨ x.val ∈ sphere (0 : ℂ) 1)
    exact ⟨fun h => ⟨h, Or.inl rfl⟩, And.left⟩

private theorem cross_bank_fiber {Z : Type*} [TopologicalSpace Z]
    (C : TwoCellSewing Z) (x y : Disk) :
    C.left x = C.right y ↔ sewnPoint (Sum.inl x) = sewnPoint (Sum.inr y) := by
  simp only [C.cross_fiber, sewnPoint, Quotient.eq]
  change (∃ z : Rim, x = rim z ∧ y = rim z) ↔
    x = y ∧ (false = true ∨ x.val ∈ sphere (0 : ℂ) 1)
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨rfl, Or.inr z.property⟩
  · rintro ⟨rfl, he | hx⟩
    · cases he
    · exact ⟨⟨x.val, hx⟩, Subtype.ext rfl, Subtype.ext rfl⟩

/-- Equal diagonal and cross-cell fibers give the homeomorphism
from the explicit two-disk sewing. -/
theorem exists_sewingHomeomorph {Z : Type*} [TopologicalSpace Z] (C : TwoCellSewing Z) :
    ∃ e : SewnDisks ≃ₜ Z, ∀ x, e (sewnPoint x) = Sum.elim C.left C.right x := by
  have hf : ∀ x y : Disk ⊕ Disk,
      sewnPoint x = sewnPoint y ↔ Sum.elim C.left C.right x = Sum.elim C.left C.right y := by
    rintro (x | x) (y | y)
    · exact ((same_bank_fiber C x y).1).symm
    · exact (cross_bank_fiber C x y).symm
    · exact eq_comm.trans ((cross_bank_fiber C y x).symm.trans eq_comm)
    · exact ((same_bank_fiber C x y).2).symm
  exact compare_maps sewnPoint_quotient (pair_quotient C.left_closed C.right_closed C.cover) hf

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells
