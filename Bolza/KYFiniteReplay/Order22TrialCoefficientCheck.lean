/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialCoefficientData
import Mathlib.Analysis.Real.Pi.Bounds

/-! Check the order-23 trial rows, including the signed mean allowance and the
quadratic diagonal correction, against the order-22 replay table. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialCoefficientCheck

open Analytic (Block MatrixEntry)
open Basic (Interval)
open PaperSkeleton.IntegratedChart.TrialTaylor
open Compare (Dat4 TableBounds mat mG)
open IntegerMatrix (Cert)
open Order22TrialCoefficientData (Slot data)

/-- Read one symmetric polynomial in the selected parity. -/
def quadraticRow (D : Dat4) : MatrixEntry → List ℤ
  | .inl ij => Model.lk [] 0 D.tP ij.val.1 ij.val.2
  | .inr ij => Model.lk [] 5 D.tQ (5 + ij.val.1) (5 + ij.val.2)

def meanRow (D : Dat4) (i : Fin 5) : List ℤ := D.tH.getD i.val []

def coefficient (row : List ℤ) (k : Fin 10) : ℚ :=
  (row.getD k.val 0 : ℚ) / 2 ^ 40

def diagonalCorrection (D : Dat4) : ℚ :=
  max 0 (35 / 1000000 - (D.ρ : ℚ) / 2 ^ 40)

def meanAllowance (D : Dat4) : ℚ := (D.η : ℚ) / 2 ^ 40 + 1 / 100000000

def areaBound (D : Dat4) : ℚ := (D.u : ℚ) / 2 ^ 100

def quadraticCorrection (D : Dat4) : MatrixEntry → ℚ
  | .inl ij => if ij.val.1 = ij.val.2 then diagonalCorrection D else 0
  | .inr ij => if ij.val.1 = ij.val.2 then diagonalCorrection D else 0

abbrev inInterval (I : Interval) (x : ℚ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def Check (D : Dat4) (B : Block) : Prop :=
  (∀ e, (quadraticRow D e).length = 10 ∧ ∀ k,
    inInterval (B.P e k) (coefficient (quadraticRow D e) k +
      if k = 0 then quadraticCorrection D e else 0)) ∧
  (∀ i, (meanRow D i).length = 10 ∧ ∀ k,
    let a := coefficient (meanRow D i) k
    let r := if k = 0 then meanAllowance D else 0
    inInterval (B.H i k) (a - r) ∧ inInterval (B.H i k) (a + r)) ∧
  (0 ≤ areaBound D ∧ areaBound D < 3 ∧ inInterval B.U (areaBound D)) ∧
  (∀ i : Fin 5, (D.NH.getD i.val 0).natAbs + D.b ≤ D.η) ∧
  Cert (n := 5) D.K D.b D.ρ (mat 0 D.NP) (mG D.GP) ∧
  Cert (n := 3) D.K D.b D.ρ (mat 5 D.NQ) (mG D.GQ)

instance (D : Dat4) (B : Block) : Decidable (Check D B) := by
  unfold Check
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
theorem all_checks : ∀ i : Slot, Check (data i) Order22Data.data.blocks[i.val] := by
  decide +kernel

/-- The integer Gram and mean certificates required by the evaluated rule. -/
theorem tableBounds (i : Slot) : TableBounds (data i) (data i).u := by
  obtain ⟨_, _, _, hη, hP, hQ⟩ := all_checks i
  exact ⟨fun k hk => hη ⟨k, hk⟩, le_rfl, hP, hQ⟩

/-- The rational area budget gives the same admissible real budget. -/
theorem area_bound (i : Slot) :
    let U : ℝ := areaBound (data i)
    (Order22Data.data.blocks[i.val]).U.contains U ∧ 0 ≤ U ∧ U < Real.pi := by
  obtain ⟨h0, h3, hRange⟩ := (all_checks i).2.2.1
  have h3' : ((areaBound (data i) : ℚ) : ℝ) < 3 := by exact_mod_cast h3
  exact ⟨⟨Rat.cast_le.mpr hRange.1, Rat.cast_le.mpr hRange.2⟩, by exact_mod_cast h0,
    h3'.trans Real.pi_gt_three⟩

end Bolza.KYFiniteReplay.Order22TrialCoefficientCheck

#print axioms Bolza.KYFiniteReplay.Order22TrialCoefficientCheck.all_checks
#print axioms Bolza.KYFiniteReplay.Order22TrialCoefficientCheck.tableBounds
#print axioms Bolza.KYFiniteReplay.Order22TrialCoefficientCheck.area_bound
