/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCutSquareTorus
public import Bolza.ThetaFamily.Dumbbell.Topology
import Bolza.HyperbolicPants.Topology
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorMarkedPantsSewing

open Set Topology
open Bolza.PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPants.Gluing
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.Topology (incl_continuous)
open HyperellipticQuotientG9SeparatorCutSquareTorus
open HyperellipticQuotientG9SeparatorTorusPieces (squareTorus)

/-- The two cut ends, with a common angular label. -/
def cutEnd (e : Bool) (θ : UnitAddCircle) : cutPants :=
  ⟨(if e then 1 else 0, θ), by
    left
    cases e
    · change ¬ (0 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
      norm_num [mem_Ioo]
    · change ¬ (1 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
      norm_num [mem_Ioo]⟩

private theorem cut_fibers (p q : cutPants) :
    cutProjection p = cutProjection q ↔
      p = q ∨ ∃ e θ, p = cutEnd e θ ∧ q = cutEnd (!e) θ := by
  rw [cutProjection_eq_iff]
  constructor
  · rintro ⟨hθ, hr | h | h⟩
    · exact Or.inl (Subtype.ext (Prod.ext hr hθ))
    · exact Or.inr ⟨false, p.val.2,
        Subtype.ext (Prod.ext h.1 rfl), Subtype.ext (Prod.ext h.2 hθ.symm)⟩
    · exact Or.inr ⟨true, p.val.2,
        Subtype.ext (Prod.ext h.1 rfl), Subtype.ext (Prod.ext h.2 hθ.symm)⟩
  · rintro (rfl | ⟨e, θ, rfl, rfl⟩)
    · exact ⟨rfl, Or.inl rfl⟩
    · cases e
      · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private theorem self_sewing_index (i : Fin 3) (e b : Bool)
    (h₀ : endSide i e = b) (h₁ : endSide i (!e) = b) : i = loopIndex b := by
  exact (show ∀ (j : Fin 3) (a c : Bool),
    endSide j a = c → endSide j (!a) = c → j = loopIndex c from by decide +kernel) i e b h₀ h₁

/-- Matching the two parameterized cuffs accounts for every nontrivial
fiber of the closed-side sewing. -/
theorem marked_cut_fibers (l : Lengths) (t : Triple) (b : Bool)
    (F : cutPants ≃ₜ Pants (hexagon l b))
    (g : UnitAddCircle ≃ₜ AddCircle (l.val (loopIndex b)))
    (hF : ∀ e θ, (⟨b, F (cutEnd e θ)⟩ : Representatives l) =
      endPoint l t (loopIndex b) e (g θ)) (p q : cutPants) :
    cutProjection p = cutProjection q ↔ incl l t b (F p) = incl l t b (F q) := by
  rw [cut_fibers]
  change _ ↔ proj l t ⟨b, F p⟩ = proj l t ⟨b, F q⟩
  rw [proj_eq_iff]
  constructor
  · rintro (rfl | ⟨e, θ, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨loopIndex b, e, g θ, hF e θ, hF (!e) θ⟩
  · rintro (he | ⟨i, e, s, hp, hq⟩)
    · exact Or.inl (F.injective (same_side_injective l b he))
    · have hi := self_sewing_index i e b
        (congrArg Sigma.fst hp).symm (congrArg Sigma.fst hq).symm
      subst i
      obtain ⟨θ, rfl⟩ := g.surjective s
      exact Or.inr ⟨e, θ,
        F.injective (same_side_injective l b (hp.trans (hF e θ).symm)),
        F.injective (same_side_injective l b (hq.trans (hF (!e) θ).symm))⟩

/-- Sew the marked cylinder cut to the corresponding closed dumbbell side. -/
@[no_expose] def marked_sewn_side (l : Lengths) (t : Triple) (b : Bool)
    (F : cutPants ≃ₜ Pants (hexagon l b))
    (g : UnitAddCircle ≃ₜ AddCircle (l.val (loopIndex b)))
    (hF : ∀ e θ, (⟨b, F (cutEnd e θ)⟩ : Representatives l) =
      endPoint l t (loopIndex b) e (g θ)) :
    squareTorus ≃ₜ range (incl l t b) := by
  let f : C(Pants (hexagon l b), range (incl l t b)) :=
    ⟨fun p => ⟨incl l t b p, mem_range_self p⟩,
      (incl_continuous l t b).subtype_mk _⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, p, rfl⟩
    exact ⟨p, rfl⟩
  let E : Quotient (Setoid.ker f) ≃ₜ range (incl l t b) :=
    IsQuotientMap.homeomorph (f := f)
      (f.continuous.isClosedMap.isQuotientMap f.continuous hsurj)
  have hker (p q : cutPants) :
      (Setoid.ker cutProjection).r p q ↔ (Setoid.ker f).r (F p) (F q) := by
    change cutProjection p = cutProjection q ↔ f (F p) = f (F q)
    have hfibres := marked_cut_fibers l t b F g hF p q
    exact ⟨fun h => Subtype.ext (hfibres.mp h),
      fun h => hfibres.mpr (congrArg Subtype.val h)⟩
  exact cutProjection_homeomorph.symm.trans ((Homeomorph.Quotient.congr F hker).trans E)

end Bolza.HyperellipticQuotientG9SeparatorMarkedPantsSewing
