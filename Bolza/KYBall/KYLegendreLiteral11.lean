/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreLiteralSymmetry

/-! Corrected order-11 Legendre rows. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYLegendreLiteral11

open KYLegendreDyadicRows
open KYLegendreLiteralSymmetry

def r7 : Row :=
  ⟨41127032485322845089591354841, 964438542383769, 964438542383770, 65638209457600, 65638209457601⟩

def r8 : Row :=
  ⟨57848601757736820334399771743, 1349764634520909, 1349764634520910, 52436032782307, 52436032782308⟩

def r9 : Row :=
  ⟨70280339814752477060311572315, 2433222729545959, 2433222729545960, 35347731570449, 35347731570450⟩

def r10 : Row :=
  ⟨77503259103706535983606584847, 8129595274521203, 8129595274521204, 15669308632540, 15669308632541⟩

def rows : Fin 11 → Row :=
  ![mirror r10, mirror r9, mirror r8, mirror r7,
    mirror row11Positive, row11Zero, row11Positive, r7,
    r8, r9, r10]

theorem rows_symm (i : Fin 11) : rows i.rev = mirror (rows i) := by
  fin_cases i <;> rfl

theorem rows_sep : ∀ i j : Fin 11, i < j → (rows i).c + 1 ≤ (rows j).c - 1 := by
  decide +kernel

theorem check7 : Checks 11 mass11 r7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check8 : Checks 11 mass11 r8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check9 : Checks 11 mass11 r9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem check10 : Checks 11 mass11 r10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem half_checks : ∀ i : Fin 11, i.rev ≤ i → Checks 11 mass11 (rows i) := by
  intro i hi
  fin_cases i <;>
    first
    | exact row11Zero_check
    | exact row11Positive_check
    | exact check7
    | exact check8
    | exact check9
    | exact check10
    | exfalso; revert hi; decide +kernel

theorem ordered : ∃ σ : Equiv.Perm (Fin 11), Ordered 11 rows σ := by
  apply ordered_of_half 11 (by norm_num) rows rows_symm rows_sep
  intro i hi
  exact row_enclosure 11 (by norm_num) mass11 (rows i) mass11_check (half_checks i hi)

end Bolza.KYBall.KYLegendreLiteral11
