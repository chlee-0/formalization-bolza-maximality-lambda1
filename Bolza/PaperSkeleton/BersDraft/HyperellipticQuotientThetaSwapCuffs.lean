/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleSwap
public import Bolza.ThetaFamily.DoubleDecomposition.SewnSides
public import Bolza.ThetaFamily.DoubleCuffs
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCuffs

open Set
open HyperbolicPolygons.Hexagon
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleSwap ThetaFamily.DoubleTopology
open ThetaFamily.DoubleCuffs ThetaFamily.DoubleDecomposition.SewnSides
open ThetaFamily.Fold (fold fold_fixed_iff fold_fixed_distinct)

variable (H : RightAngledHexagon) (t : Fin 3 → ℝ)

theorem swap_invol (x : Double H t) : swap H t (swap H t x) = x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  change swap H t (swap H t (incl H t b p)) = incl H t b p
  cases b <;> simp only [swap_incl, Bool.not_true, Bool.not_false]

/-- Apply the cuff pairing to express the swapped point using the first copy. -/
theorem swap_cuffParam (i : Fin 3) (s : AddCircle (period H i)) :
    swap H t (incl H t false (cuffParam H i s)) =
      incl H t false (cuffParam H i (fold (period H i) (t i) s)) := by
  rw [swap_incl]
  exact (incl_eq_iff H t true false _ _).mpr (Or.inr ⟨by simp, i, s, rfl, rfl⟩)

theorem swap_image_sewnCuff (i : Fin 3) :
    swap H t '' sewnCuff H t i = sewnCuff H t i := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    change swap H t (incl H t false (cuffParam H i s)) ∈ sewnCuff H t i
    rw [swap_cuffParam]
    exact mem_range_self _
  · rintro ⟨s, rfl⟩
    refine ⟨swap H t (incl H t false (cuffParam H i s)), ?_, swap_invol H t _⟩
    rw [swap_cuffParam]
    exact mem_range_self _

/-- Two fixed parameters for the fold on the labelled sewn cuff. -/
def cuffFixedPoint (i : Fin 3) (b : Bool) : Double H t :=
  incl H t false (cuffParam H i
    ((if b then t i / 2 + period H i / 2 else t i / 2 : ℝ) : AddCircle (period H i)))

theorem cuffFixedPoint_mem (i : Fin 3) (b : Bool) :
    cuffFixedPoint H t i b ∈ sewnCuff H t i :=
  ⟨((if b then t i / 2 + period H i / 2 else t i / 2 : ℝ) : AddCircle (period H i)), rfl⟩

theorem cuffFixedPoint_injective (i : Fin 3) : Function.Injective (cuffFixedPoint H t i) := by
  have hd : cuffFixedPoint H t i false ≠ cuffFixedPoint H t i true := by
    intro he
    change incl H t false (cuffParam H i ((t i / 2 : ℝ) : AddCircle (period H i))) =
      incl H t false (cuffParam H i ((t i / 2 + period H i / 2 : ℝ) : AddCircle (period H i))) at he
    have hs := cuffParam_injective H i ((incl_closedEmbedding H t false).injective he)
    exact fold_fixed_distinct (period H i) (t i) (period_pos H i) hs
  intro a b he
  cases a <;> cases b
  · rfl
  · exact (hd he).elim
  · exact (hd he.symm).elim
  · rfl

theorem swap_fixed_on_sewnCuff (i : Fin 3) :
    {x ∈ sewnCuff H t i | swap H t x = x} = range (cuffFixedPoint H t i) := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hs⟩
    change swap H t (incl H t false (cuffParam H i s)) = _ at hs
    rw [swap_cuffParam] at hs
    have hf := cuffParam_injective H i ((incl_closedEmbedding H t false).injective hs)
    rcases (fold_fixed_iff _ _ _).mp hf with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨cuffFixedPoint_mem H t i b, ?_⟩
    apply (swap_fixed_iff H t _).mpr
    cases b
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

theorem swap_sewnCuff_fixed_card (i : Fin 3) :
    {x ∈ sewnCuff H t i | swap H t x = x}.ncard = 2 := by
  rw [swap_fixed_on_sewnCuff, ncard_range_of_injective (cuffFixedPoint_injective H t i)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCuffs
