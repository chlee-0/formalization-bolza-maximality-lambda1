/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualMomentRows
import Bolza.KYBall.KleinResidualRecurrence

/-! The common denominator and cached triangular moment lookup for the
literal KY trial. -/

namespace Bolza.KYBall.KleinResidualMomentLookup

set_option autoImplicit false

open KleinResidualIntegerMoments (IntPair eval)
open KleinResidualMomentRows (momentRow momentRow_get eval_row eval_moment)
open KleinResidualRecurrence (angularIntegral angBase angSuccI angSuccJ moment_eq_angular)

def angularScale : ℕ := 821466294967852582394423548501490929043975928152625

def radialScale : ℕ := 591133442051411133755680800

def commonDenominator : ℤ := 2 * (angularScale : ℤ) * (radialScale : ℤ)

theorem commonDenominator_pos : 0 < commonDenominator := by
  norm_num [commonDenominator, angularScale, radialScale]

private theorem odd_div_fin : ∀ k : Fin 63, 2 * k.val + 1 ∣ angularScale := by
  decide +kernel

private theorem radial_div_fin : ∀ k : Fin 63, k.val + 1 ∣ radialScale := by
  decide +kernel

private def table : Array (List IntPair) :=
  Array.ofFn fun j : Fin 16 => momentRow angularScale radialScale j.val

def lookup (i j : ℕ) : IntPair :=
  if hj : j < table.size then (table[j][i]?).getD (0, 0) else (0, 0)

/-- The lookup can use any literal rows equal to these recurrence rows. -/
theorem lookup_eq_row (i j : ℕ) :
    lookup i j =
      if j < 16 then ((momentRow angularScale radialScale j)[i]?).getD (0, 0) else (0, 0) := by
  have hs : table.size = 16 := by rw [table, Array.size_ofFn]
  by_cases hj : j < 16
  · have ht : j < table.size := hs.symm ▸ hj
    rw [lookup, dif_pos ht, if_pos hj]
    simp only [table, Array.getElem_ofFn]
  · have ht : ¬ j < table.size := hs.symm ▸ hj
    rw [lookup, dif_neg ht, if_neg hj]

theorem eval_lookup (i j : ℕ) (h : i + 4 * j ≤ 62) :
    eval (lookup i j) = (commonDenominator : ℝ) *
      KleinResidualQuadraticMoments.eval (KleinResidualQuadraticMoments.M i j) := by
  have hj : j < table.size := by
    rw [table, Array.size_ofFn]
    omega
  have hread : lookup i j = KleinResidualMomentRows.moment angularScale radialScale i j := by
    rw [lookup, dif_pos hj]
    simp only [table, Array.getElem_ofFn]
    exact momentRow_get angularScale radialScale i j h
  have hK : i + 4 * j + 1 ∣ radialScale := radial_div_fin ⟨i + 4 * j, by omega⟩
  have hr := eval_row angularScale (fun k hk => odd_div_fin ⟨k, by omega⟩)
    angularIntegral angBase angSuccJ angSuccI i j 0 (by omega)
  rw [hread, eval_moment angularScale radialScale i j hK _ hr, moment_eq_angular]
  norm_num [commonDenominator]

end Bolza.KYBall.KleinResidualMomentLookup

#print axioms Bolza.KYBall.KleinResidualMomentLookup.eval_lookup

#print axioms Bolza.KYBall.KleinResidualMomentLookup.lookup_eq_row
