/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineWindow

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBasic
open Set

variable {X : GenusTwo}

/-- A trace on a parametrized line, with the common intersection at
parameter zero, fixed endpoints, and no fixed point in its interior. -/
structure LineWindow (h : Hyperelliptic X) (f : ℝ → X.val.carrier) (U : Set X.val.carrier) where
  lower : ℝ
  upper : ℝ
  lower_neg : lower < 0
  upper_pos : 0 < upper
  trace_eq : U = f '' Icc lower upper
  lower_fixed : f lower ∈ fixedPoints h
  upper_fixed : f upper ∈ fixedPoints h
  interior_free : ∀ s ∈ Ioo lower upper, f s ∉ fixedPoints h

/-- Reversing the arclength coordinate exchanges the fixed endpoints. -/
def reverseWindow {h : Hyperelliptic X} {f : ℝ → X.val.carrier} {U : Set X.val.carrier}
    (W : LineWindow h f U) : LineWindow h (fun s => f (-s)) U where
  lower := -W.upper
  upper := -W.lower
  lower_neg := neg_neg_of_pos W.upper_pos
  upper_pos := neg_pos.mpr W.lower_neg
  trace_eq := W.trace_eq.trans (by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨-s, ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩, ?_⟩
      change f (-(-s)) = f s
      rw [neg_neg]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨-s, ⟨by simpa only [neg_neg] using neg_le_neg hs.2,
        by simpa only [neg_neg] using neg_le_neg hs.1⟩, rfl⟩)
  lower_fixed := by simpa only [neg_neg] using W.upper_fixed
  upper_fixed := by simpa only [neg_neg] using W.lower_fixed
  interior_free := fun s hs => W.interior_free (-s)
    ⟨by linarith only [hs.2], by linarith only [hs.1]⟩

/-- Two windows on the same line through an interior intersection have
the same endpoints. Otherwise one window contains a fixed point of
the other in its interior. -/
theorem window_trace_eq {h : Hyperelliptic X} {f : ℝ → X.val.carrier} {U V : Set X.val.carrier}
    (A : LineWindow h f U) (B : LineWindow h f V) : U = V := by
  have hleft (P : LineWindow h f U) (Q : LineWindow h f V)
      (hlt : P.lower < Q.lower) : False :=
    P.interior_free Q.lower ⟨hlt, Q.lower_neg.trans P.upper_pos⟩ Q.lower_fixed
  have hlo : A.lower = B.lower := by
    apply le_antisymm
    · refine le_of_not_gt fun hlt => ?_
      exact B.interior_free A.lower ⟨hlt, A.lower_neg.trans B.upper_pos⟩ A.lower_fixed
    · exact le_of_not_gt (hleft A B)
  have hhi : A.upper = B.upper := by
    apply le_antisymm
    · refine le_of_not_gt fun hlt => ?_
      exact A.interior_free B.upper ⟨A.lower_neg.trans B.upper_pos, hlt⟩ B.upper_fixed
    · refine le_of_not_gt fun hlt => ?_
      exact B.interior_free A.upper ⟨B.lower_neg.trans A.upper_pos, hlt⟩ A.upper_fixed
  rw [A.trace_eq, B.trace_eq, hlo, hhi]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientLineWindow
