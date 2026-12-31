/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryIndex

/-! The exact kernel needed when the geometric quotient is used in the sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftKernel

open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
open Bolza.SpectralTrace.BolzaTriangleGeometryIndex

theorem reduceDeck_ker : reduceDeck.ker = Subgroup.zpowers centralTurn := by
  have hinj : Function.Injective reduceAgain := by
    intro x y h
    obtain ⟨x, rfl⟩ := reverse_reduction_surjective x
    obtain ⟨y, rfl⟩ := reverse_reduction_surjective y
    have hleft (z : TauCeti.TriangleGroup 2 3 4) : reduceAgain (reverseReduction z) = z :=
      DFunLike.congr_fun reduce_reverse z
    rw [hleft, hleft] at h
    exact congrArg reverseReduction h
  ext a
  change reduceDeck a = 1 ↔ a ∈ centralSubgroup
  have ha : reduceAgain (reducedProjection a) = reduceDeck a := by
    rw [reduceAgain, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  constructor
  · intro h
    apply (QuotientGroup.eq_one_iff (N := centralSubgroup) a).mp
    apply hinj
    change reduceAgain (reducedProjection a) = reduceAgain 1
    rw [ha, map_one, h]
  · intro h
    have h' : reducedProjection a = 1 := (QuotientGroup.eq_one_iff (N := centralSubgroup) a).mpr h
    rw [← ha, h', map_one]

theorem reduceDeck_ker_of_quarter_fourth (q : deckQuotient) (hq : q ^ 4 = centralTurn) :
    reduceDeck.ker = Subgroup.zpowers (q ^ 4) := by
  rw [hq, reduceDeck_ker]

end Bolza.SpectralTrace.NativeDeckLiftKernel
