/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalDiskAttachmentRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalDiskAttachmentFibre

open Set Function
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment

/-- Cross equality in an arc attachment occurs exactly at a matching
parameter. This records both representatives of each gluing fibre. -/
theorem arcAttachment_cross_iff {I A B : Type} (a : I → A) (b : I → B)
    (hb : Injective b) (x : A) (y : B) :
    leftPoint a b x = rightPoint a b y ↔ ∃ t, x = a t ∧ y = b t := by
  classical
  let codeRight (z : B) : Option A :=
    if h : z ∈ range b then some (a (Classical.choose h)) else none
  have hc (t : I) : codeRight (b t) = some (a t) := by
    let h : b t ∈ range b := mem_range_self t
    have ht : Classical.choose h = t := hb (Classical.choose_spec h)
    unfold codeRight
    rw [dif_pos h, ht]
  let code : ArcAttachment a b → Option A :=
    Quot.lift (Sum.elim some codeRight) (by
      rintro _ _ ⟨t, rfl, rfl⟩
      exact (hc t).symm)
  constructor
  · intro h
    have he : some x = codeRight y := congrArg code h
    by_cases hy : y ∈ range b
    · obtain ⟨t, rfl⟩ := hy
      exact ⟨t, Option.some.inj (he.trans (hc t)), rfl⟩
    · have hn : codeRight y = none := dif_neg hy
      rw [hn] at he
      cases he
  · rintro ⟨t, rfl, rfl⟩
    exact Quot.sound ⟨t, rfl, rfl⟩

end Bolza.CutMeshPlanarNormalDiskAttachmentFibre
