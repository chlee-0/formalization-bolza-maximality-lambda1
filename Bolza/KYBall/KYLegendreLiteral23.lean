/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreLiteral23Rows11To14
import Bolza.KYBall.KYLegendreLiteral23Rows15To18
import Bolza.KYBall.KYLegendreLiteral23Rows19To22

/-! The full corrected order-23 rule, identified by the checked half-table. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreLiteral23

open KYLegendreDyadicRows (Checks row_enclosure)
open KYLegendreLiteralSymmetry (Ordered ordered_of_half)
open KYLegendreLiteral23Data (mass23 mass23_check rows rows_symm rows_sep)
open KYLegendreLiteral23Rows11To14
open KYLegendreLiteral23Rows15To18
open KYLegendreLiteral23Rows19To22

theorem half_checks : ∀ i : Fin 23, i.rev ≤ i → Checks 23 mass23 (rows i) := by
  intro i hi
  fin_cases i <;>
    first
    | exact check11
    | exact check12
    | exact check13
    | exact check14
    | exact check15
    | exact check16
    | exact check17
    | exact check18
    | exact check19
    | exact check20
    | exact check21
    | exact check22
    | exfalso; revert hi; decide +kernel

theorem ordered : ∃ σ : Equiv.Perm (Fin 23), Ordered 23 rows σ := by
  apply ordered_of_half 23 (by norm_num) rows rows_symm rows_sep
  intro i hi
  exact row_enclosure 23 (by norm_num) mass23 (rows i) mass23_check (half_checks i hi)

end Bolza.KYBall.KYLegendreLiteral23
