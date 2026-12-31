/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeQuotient

open _root_.Topology
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient

/-- Descend the map from the two closed pants once its fibers are exactly the
sewing relation. This includes pairs in a single pants at a loop cuff. -/
theorem exists_homeomorph_of_fibers {l : Lengths} {t : Triple} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (f : Representatives l → Y) (hc : Continuous f)
    (hs : Function.Surjective f) (hf : ∀ x y, f x = f y ↔ x = y ∨ Paired l t x y) :
    ∃ F : Dumbbell l t ≃ₜ Y, ∀ x, F (proj l t x) = f x := by
  let g : Dumbbell l t → Y := _root_.Quotient.lift f (fun x y h => (hf x y).mpr h)
  have hg (x : Representatives l) : g (proj l t x) = f x := rfl
  have hgc : Continuous g := (proj_quotient l t).continuous_iff.mpr hc
  have hgi : Function.Injective g := by
    intro u v huv
    obtain ⟨x, rfl⟩ := (proj_quotient l t).surjective u
    obtain ⟨y, rfl⟩ := (proj_quotient l t).surjective v
    exact (proj_eq_iff x y).mpr ((hf x y).mp huv)
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨proj l t x, hg x⟩
  let F := (Equiv.ofBijective g ⟨hgi, hgs⟩).toHomeomorphOfContinuousClosed hgc hgc.isClosedMap
  exact ⟨F, hg⟩

end Bolza.ThetaFamily.Dumbbell.RealizeQuotient
