/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PlanarHalfDisk
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

open Set Metric Topology Function
open ThinPartFermi (Plane)

abbrev Disk := closedBall (0 : Plane) 1
abbrev Upper := {z : Disk // 0 ≤ z.val.2}
abbrev Lower := {z : Disk // z.val.2 ≤ 0}

variable {I A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def attachRelation (a : I → A) (b : I → B) (x y : A ⊕ B) : Prop :=
  ∃ t, x = Sum.inl (a t) ∧ y = Sum.inr (b t)

abbrev ArcAttachment (a : I → A) (b : I → B) :=
  Quot (attachRelation a b)

def leftPoint (a : I → A) (b : I → B) (x : A) : ArcAttachment a b :=
  Quot.mk (attachRelation a b) (Sum.inl x)

def rightPoint (a : I → A) (b : I → B) (y : B) : ArcAttachment a b :=
  Quot.mk (attachRelation a b) (Sum.inr y)

private def halfPoint (e : A ≃ₜ Upper) (g : B ≃ₜ Lower) : A ⊕ B → Disk :=
  Sum.elim (fun x => (e x).val) (fun y => (g y).val)

private theorem halfPoint_respects {a : I → A} {b : I → B} {e : A ≃ₜ Upper} {g : B ≃ₜ Lower}
    (hmatch : ∀ t, (e (a t)).val = (g (b t)).val) :
    ∀ x y, attachRelation a b x y → halfPoint e g x = halfPoint e g y := by
  rintro x y ⟨t, rfl, rfl⟩
  exact hmatch t

private theorem halfPoint_surjective (e : A ≃ₜ Upper) (g : B ≃ₜ Lower) :
    Surjective (halfPoint e g) := by
  intro z
  rcases le_total 0 z.val.2 with hz | hz
  · obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    exact ⟨Sum.inl x, congrArg Subtype.val hx⟩
  · obtain ⟨y, hy⟩ := g.surjective ⟨z, hz⟩
    exact ⟨Sum.inr y, congrArg Subtype.val hy⟩

private theorem halfPoint_cross {a : I → A} {b : I → B} {e : A ≃ₜ Upper} {g : B ≃ₜ Lower}
    (hmatch : ∀ t, (e (a t)).val = (g (b t)).val)
    (hdiam : ∀ z : Disk, z.val.2 = 0 → ∃ t, (e (a t)).val = z)
    (x : A) (y : B) (h : (e x).val = (g y).val) :
    leftPoint a b x = rightPoint a b y := by
  have hz : (e x).val.val.2 = 0 := le_antisymm (h.symm ▸ (g y).property) (e x).property
  obtain ⟨t, ht⟩ := hdiam (e x).val hz
  have hx : x = a t := e.injective (Subtype.ext ht.symm)
  have hy : y = b t := g.injective (Subtype.ext (h.symm.trans (ht.symm.trans (hmatch t))))
  exact Quot.sound ⟨t, congrArg Sum.inl hx, congrArg Sum.inr hy⟩

private theorem halfPoint_fibres {a : I → A} {b : I → B} {e : A ≃ₜ Upper} {g : B ≃ₜ Lower}
    (hmatch : ∀ t, (e (a t)).val = (g (b t)).val)
    (hdiam : ∀ z : Disk, z.val.2 = 0 → ∃ t, (e (a t)).val = z) :
    ∀ x y, halfPoint e g x = halfPoint e g y →
      Quot.mk (attachRelation a b) x = Quot.mk (attachRelation a b) y := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg (leftPoint a b) (e.injective (Subtype.ext h))
    | inr y => exact halfPoint_cross hmatch hdiam x y h
  | inr x =>
    cases y with
    | inl y => exact (halfPoint_cross hmatch hdiam y x h.symm).symm
    | inr y => exact congrArg (rightPoint a b) (g.injective (Subtype.ext h))

/-- Sew two compact pieces in normalized half-disk coordinates. The two
equations retain each point of every surviving marked arc. -/
theorem exists_arc_attachment_disk [CompactSpace A] [CompactSpace B]
    (a : I → A) (b : I → B) (e : A ≃ₜ Upper) (g : B ≃ₜ Lower)
    (hmatch : ∀ t, (e (a t)).val = (g (b t)).val)
    (hdiam : ∀ z : Disk, z.val.2 = 0 → ∃ t, (e (a t)).val = z) :
    ∃ H : ArcAttachment a b ≃ₜ Disk,
      (∀ x, H (leftPoint a b x) = (e x).val) ∧
      (∀ y, H (rightPoint a b y) = (g y).val) := by
  let F : ArcAttachment a b → Disk := Quot.lift (halfPoint e g) (halfPoint_respects hmatch)
  have hc : Continuous F := continuous_quot_lift _
    ((continuous_subtypeVal.comp e.continuous).sumElim (continuous_subtypeVal.comp g.continuous))
  have hi : Injective F := by
    intro x y h
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    exact halfPoint_fibres hmatch hdiam p q h
  have hs : Surjective F := by
    intro z
    obtain ⟨p, hp⟩ := halfPoint_surjective e g z
    exact ⟨Quot.mk _ p, hp⟩
  exact ⟨(Equiv.ofBijective F ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    fun _ => rfl, fun _ => rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
