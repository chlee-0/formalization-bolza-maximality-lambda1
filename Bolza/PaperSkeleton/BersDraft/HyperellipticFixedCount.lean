/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticCuffFixed
public import Bolza.PaperSkeleton.BersDraft.HyperellipticSeam
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticFixedCount

open Set
open HyperbolicPants.Gluing
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.DoubleDecomposition.PantsInterior
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open ThetaFamily.Dumbbell.PantsCuffTrace
open HyperellipticHexagon HyperellipticPants HyperellipticSewing
open HyperellipticSeam HyperellipticCuffFixed

variable {l : Lengths} {t : Triple}

private def seamPoint (l : Lengths) (t : Triple) (b : Bool) : Dumbbell l t :=
  incl l t b (left (hexagon l b) (seamMidpoint (hexagon l b)))

private theorem endPoint_ne_seam (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)) (b : Bool) :
    endPoint l t i e s ≠ ⟨b, left (hexagon l b) (seamMidpoint (hexagon l b))⟩ := by
  intro h
  obtain ⟨j, hj⟩ := endPoint_on_cuff h
  have hp := (piece_mem_pantsOpen (hexagon l b) false (seamMidpoint (hexagon l b))).mpr
    (seamMidpoint_strict (hexagon l b))
  exact hp (mem_iUnion.mpr ⟨j, hj⟩)

private theorem seamPoint_injective : Function.Injective (seamPoint l t) := by
  intro b c h
  rcases (proj_eq_iff _ _).mp h with he | ⟨i, e, s, hx, _⟩
  · exact congrArg Sigma.fst he
  · exact (endPoint_ne_seam i e s b hx.symm).elim

private theorem seamPoint_ne_circle (b : Bool) (i : Fin 3) (s : AddCircle (l.val i)) :
    seamPoint l t b ≠ sewnCircle l t i s := by
  intro h
  rcases (proj_eq_iff _ _).mp h with he | ⟨j, e, u, hx, _⟩
  · exact endPoint_ne_seam i false s b he.symm
  · exact endPoint_ne_seam j e u b hx.symm

private theorem loopIndex_ne_zero (b : Bool) : loopIndex b ≠ 0 := by
  cases b <;> decide +kernel

private theorem loopIndex_injective : Function.Injective loopIndex := by
  intro b c
  cases b <;> cases c <;> decide +kernel

private def fixedPoint (l : Lengths) (t : Triple) : Bool ⊕ (Bool × Bool) → Dumbbell l t
  | .inl b => seamPoint l t b
  | .inr (b, k) => sewnCircle l t (loopIndex b) (loopFixedParam l t (loopIndex b) k)

private theorem fixedPoint_injective : Function.Injective (fixedPoint l t) := by
  rintro (b | ⟨b, k⟩) (c | ⟨c, m⟩) h
  · exact congrArg Sum.inl (seamPoint_injective h)
  · exact (seamPoint_ne_circle b _ _ h).elim
  · exact (seamPoint_ne_circle c _ _ h.symm).elim
  · have hbc : b = c := by
      by_contra hne
      have hi : loopIndex b ≠ loopIndex c := fun he => hne (loopIndex_injective he)
      have hd := sewnCircles_disjoint l t hi
      exact (disjoint_left.mp hd) (mem_range_self (loopFixedParam l t (loopIndex b) k))
        ⟨loopFixedParam l t (loopIndex c) m, h.symm⟩
    subst c
    have hkm := loopFixedParam_injective (l := l) (t := t) (loopIndex b)
      (sewnCircle_injective l t (loopIndex b) h)
    subst m
    rfl

private theorem proj_endPoint_circle (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)) :
    sewnCircle l t i s = proj l t (endPoint l t i e s) := by
  cases e
  · rfl
  · exact glue_eq l t i s

private theorem circle_fixed_in_range (S : ∀ b, HexagonReflection (hexagon l b))
    (i : Fin 3) (s : AddCircle (l.val i))
    (h : sewnReflection S t (sewnCircle l t i s) = sewnCircle l t i s) :
    sewnCircle l t i s ∈ range (fixedPoint l t) := by
  have he := sewnCircle_injective l t i ((sewnReflection_circle S i s).symm.trans h)
  fin_cases i
  · exact (separator_no_fixed s he).elim
  · obtain ⟨k, hk⟩ := (loop_fixed_iff _ (loopIndex_ne_zero false) s).mp he
    exact ⟨Sum.inr (false, k), congrArg (sewnCircle l t (loopIndex false)) hk.symm⟩
  · obtain ⟨k, hk⟩ := (loop_fixed_iff _ (loopIndex_ne_zero true) s).mp he
    exact ⟨Sum.inr (true, k), congrArg (sewnCircle l t (loopIndex true)) hk.symm⟩

private theorem fixedPoint_eq_range (S : ∀ b, HexagonReflection (hexagon l b)) :
    {x | sewnReflection S t x = x} = range (fixedPoint l t) := by
  ext x
  constructor
  · intro hx
    change sewnReflection S t x = x at hx
    obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient l t).surjective x
    have h := (proj_eq_iff _ _).mp ((sewnReflection_proj S t ⟨b, p⟩).symm.trans hx)
    rcases h with he | ⟨i, e, s, _, hr⟩
    · have hp := eq_seamMidpoint_of_fixed_pants (S b) (same_side_injective l b he)
      exact ⟨Sum.inl b, congrArg (incl l t b) hp.symm⟩
    · have hc := (proj_endPoint_circle i (!e) s).trans (congrArg (proj l t) hr).symm
      rw [← hc] at hx ⊢
      exact circle_fixed_in_range S i s hx
  · rintro ⟨tag, rfl⟩
    change sewnReflection S t (fixedPoint l t tag) = fixedPoint l t tag
    rcases tag with b | ⟨b, k⟩
    · change sewnReflection S t (proj l t ⟨b, left _ (seamMidpoint _)⟩) = _
      rw [sewnReflection_proj]
      exact congrArg (incl l t b) (pantsReflection_seamMidpoint (S b))
    · change sewnReflection S t (sewnCircle l t (loopIndex b) (loopFixedParam l t (loopIndex b) k)) = _
      rw [sewnReflection_circle]
      exact congrArg (sewnCircle l t (loopIndex b))
        ((loop_fixed_iff _ (loopIndex_ne_zero b) _).mpr ⟨k, rfl⟩)

/-- Two seam midpoints and two fixed points on each loop exhaust the
fixed set of the sewn involution. -/
theorem sewnReflection_fixed_card (S : ∀ b, HexagonReflection (hexagon l b)) :
    {x | sewnReflection S t x = x}.ncard = 6 := by
  rw [fixedPoint_eq_range S, ncard_range_of_injective fixedPoint_injective]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

end Bolza.PaperSkeleton.BersDraft.HyperellipticFixedCount
