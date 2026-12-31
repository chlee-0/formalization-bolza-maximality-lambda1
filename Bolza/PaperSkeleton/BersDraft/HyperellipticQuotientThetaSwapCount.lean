/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCuffs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCount

open Set HyperbolicPolygons.Hexagon
open ThetaFamily.Double ThetaFamily.DoubleSwap ThetaFamily.DoubleTopology
open ThetaFamily.DoubleCuffs ThetaFamily.DoubleDecomposition.SewnSides
open HyperellipticQuotientThetaSwapCuffs

variable (H : RightAngledHexagon) (t : Fin 3 → ℝ)

private def fixedPoint (z : Fin 3 × Bool) : Double H t := cuffFixedPoint H t z.1 z.2

private theorem sewnCuffs_disjoint {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (sewnCuff H t i) (sewnCuff H t j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨u, hu⟩
  have h := (incl_closedEmbedding H t false).injective hu
  exact Set.disjoint_left.mp (cuffParam_disjoint H hij) (mem_range_self s) ⟨u, h⟩

private theorem fixedPoint_injective : Function.Injective (fixedPoint H t) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have hij : i = j := by
    by_contra hn
    apply Set.disjoint_left.mp (sewnCuffs_disjoint H t hn) (cuffFixedPoint_mem H t i b)
    have hp : cuffFixedPoint H t i b = cuffFixedPoint H t j c := he
    rw [hp]
    exact cuffFixedPoint_mem H t j c
  subst j
  exact Prod.ext rfl (cuffFixedPoint_injective H t i he)

private theorem fixed_set_eq_range : {x | swap H t x = x} = range (fixedPoint H t) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (swap_fixed_iff H t x).mp hx
    rcases hi with hi | hi
    · exact ⟨(i, false), hi.symm⟩
    · exact ⟨(i, true), hi.symm⟩
  · rintro ⟨⟨i, b⟩, rfl⟩
    apply (swap_fixed_iff H t _).mpr
    cases b
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

/-- The sewn theta double has two fixed points on each of three cuffs. -/
theorem swap_fixed_card : {x | swap H t x = x}.ncard = 6 := by
  rw [fixed_set_eq_range, ncard_range_of_injective (fixedPoint_injective H t)]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientThetaSwapCount
