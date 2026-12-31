/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.T3NativeQuarter
public import Bolza.NativeRotationCoordinates

import Mathlib.Tactic.FinCases

/-! The trial component law in the signed quarter-turn frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberRowsH1Quarter

open GluedCurve
open NativeQuarterCovariance (framePerm frameSign)

local notation "Q" => GlobalQuarter.homeomorph

/-- The accepted trial components satisfy the quarter law in the frame pair. -/
theorem component_quarter {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ)
    (c d : J → Fin 2) (i : Fin 3) (p : Space) :
    T3NativeTrialLaws.component s coef a b c d i (Q p) =
      frameSign i * T3NativeTrialLaws.component s coef a b c d (framePerm i) p := by
  fin_cases i <;>
    simp [frameSign, framePerm, T3NativeQuarter.component_quarter_zero,
      T3NativeQuarter.component_quarter_one, T3NativeQuarter.component_quarter_two]

end Bolza.NativeMemberRowsH1Quarter
