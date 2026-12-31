/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeTraceCovariance
public import Bolza.NativeQuarterSource

/-! Pointwise quarter-turn laws of the corrector and direction indices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeQuarterCovariance

open GluedCurve GeneratorTransport NativeTraceCovariance
open TraceQuadSlot T3MultipletBaseline
open scoped BigOperators

local notation "coord" => SphereGeneratorAction.coordinates
local notation "Q" => GlobalQuarter.homeomorph

/-- The quarter-turn permutation of the direction index, in the order `(X, Y, Z)`. -/
def dirPerm : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

/-- The quarter-turn signs of the direction index. -/
def dirSign : Fin 3 → ℝ := ![1, -1, -1]

theorem dirPerm_apply (n : Fin 3) : dirPerm n = NativeQuarterSource.sourceIndex n := by
  fin_cases n <;> rfl

theorem dirSign_eq : dirSign = NativeQuarterSource.sourceSign := rfl

section Corrector

theorem coordinates_even_pow_quarter (p : Space) (i : Fin 3) (n : ℕ) :
    coord (Q p) i ^ (2 * n) = coord p (framePerm i) ^ (2 * n) := by
  rw [coordinates_quarter_apply, pow_mul, mul_pow, frameSign_sq, one_mul, ← pow_mul]

theorem branch_quarter (p : Space) (i : Fin 3) :
    EquivariantRegularity.branchFactor i (Q p) =
      EquivariantRegularity.branchFactor (framePerm i) p := by
  simpa only [EquivariantRegularity.branchFactor, Nat.mul_one] using
    congrArg (fun u : ℝ => Real.sqrt (1 - u)) (coordinates_even_pow_quarter p i 1)

theorem envelope_quarter (p : Space) (n : Fin 2) : envelope n (Q p) = envelope n p := by
  have h4 : sigma4 (Q p) = sigma4 p := by
    simp only [sigma4, coordinates_quarter_zero, coordinates_quarter_one,
      coordinates_quarter_two]
    ring
  have h6 : sigma6 (Q p) = sigma6 p := by
    simp only [sigma6, coordinates_quarter_zero, coordinates_quarter_one,
      coordinates_quarter_two]
    ring
  have hb : beta (Q p) = beta p := by
    simp only [beta, EquivariantRegularity.branchFactor, coordinates_quarter_zero,
      coordinates_quarter_one, coordinates_quarter_two, neg_sq]
    ring
  simp only [envelope, invariantRow, h4, h6, hb]

theorem doubletAxis_quarter_zero (p : Space) : doubletAxis (Q p) 0 = doubletAxis p 0 := by
  simp only [doubletAxis, coordinates_quarter_zero, envelope_quarter]

theorem doubletAxis_quarter_one (p : Space) : doubletAxis (Q p) 1 = doubletAxis p 2 := by
  simp only [doubletAxis, coordinates_quarter_one, envelope_quarter, pow_mul, neg_sq]

theorem doubletAxis_quarter_two (p : Space) : doubletAxis (Q p) 2 = doubletAxis p 1 := by
  simp only [doubletAxis, coordinates_quarter_two, envelope_quarter]

theorem tripletAxial_quarter (r t u : Fin 3) (p : Space) :
    tripletAxial r t u (Q p) =
      (frameSign r * frameSign t) * tripletAxial (framePerm r) (framePerm t) (framePerm u) p := by
  unfold tripletAxial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (coord (Q p) r * coord (Q p) t) ^ 2 =
      (coord p (framePerm r) * coord p (framePerm t)) ^ 2 := by
    have h := fun i => coordinates_even_pow_quarter p i 1
    simp only [Nat.mul_one] at h
    rw [mul_pow, mul_pow, h, h]
  simp only [tripletRow, hs, coordinates_even_pow_quarter, branch_quarter]
  rw [coordinates_quarter_apply, coordinates_quarter_apply]
  ring

/-- The triplet row is symmetric in its first two axes. -/
theorem tripletAxial_comm (r t u : Fin 3) (p : Space) :
    tripletAxial r t u p = tripletAxial t r u p := by
  simp only [tripletAxial, tripletRow, mul_comm (coord p t) (coord p r),
    mul_comm (EquivariantRegularity.branchFactor t p) (EquivariantRegularity.branchFactor r p)]

theorem triplet_quarter_zero (p : Space) : tripletRaw (Q p) 0 = -tripletRaw p 0 := by
  show tripletAxial 1 2 0 (Q p) = -tripletAxial 1 2 0 p
  rw [tripletAxial_quarter]
  show (-1 : ℝ) * 1 * tripletAxial 2 1 0 p = -tripletAxial 1 2 0 p
  rw [tripletAxial_comm 2 1 0]
  ring

theorem triplet_quarter_one (p : Space) : tripletRaw (Q p) 1 = tripletRaw p 2 := by
  show tripletAxial 2 0 1 (Q p) = tripletAxial 0 1 2 p
  rw [tripletAxial_quarter]
  show (1 : ℝ) * 1 * tripletAxial 1 0 2 p = tripletAxial 0 1 2 p
  rw [tripletAxial_comm 1 0 2]
  ring

theorem triplet_quarter_two (p : Space) : tripletRaw (Q p) 2 = -tripletRaw p 1 := by
  show tripletAxial 0 1 2 (Q p) = -tripletAxial 2 0 1 p
  rw [tripletAxial_quarter]
  show (1 : ℝ) * (-1) * tripletAxial 0 2 1 p = -tripletAxial 2 0 1 p
  rw [tripletAxial_comm 0 2 1]
  ring

/-- Entrywise quarter covariance of the literal frozen matrix: the direction index uses the
Beltrami pair, the frame index the trial pair. -/
theorem chiS_quarter (p : Space) (v i : Fin 3) :
    T3Corrector.chiS v i (Q p) =
      dirSign v * frameSign i * T3Corrector.chiS (dirPerm v) (framePerm i) p := by
  have hmatrix (p : Space) (v i : Fin 3) := congrFun (congrFun (chiS_axis_matrix p) v) i
  rw [hmatrix, hmatrix]
  fin_cases v <;> fin_cases i <;>
    simp [dirSign, frameSign, dirPerm, framePerm, doubletAxis_quarter_zero,
      doubletAxis_quarter_one, doubletAxis_quarter_two, triplet_quarter_zero,
      triplet_quarter_one, triplet_quarter_two] <;> ring

theorem correctorValue_quarter (p : Space) (q : K) (i : Fin 3) (w : ℝ) :
    T3Corrector.correctorValue w q.1 i (Q p) =
      frameSign i * T3Corrector.correctorValue w
        (signedDirection dirPerm dirSign dirSign q).1 (framePerm i) p := by
  unfold T3Corrector.correctorValue
  have hsum : (∑ v, q.1 v * T3Corrector.chiS v i (Q p)) =
      frameSign i * ∑ j, (signedDirection dirPerm dirSign dirSign q).1 j *
        T3Corrector.chiS j (framePerm i) p := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ v, frameSign i *
          ((signedDirection dirPerm dirSign dirSign q).1 (dirPerm v) *
            T3Corrector.chiS (dirPerm v) (framePerm i) p) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [chiS_quarter]
        simp only [signedDirection, Equiv.symm_apply_apply]
        ring
      _ = _ := Equiv.sum_comp dirPerm (fun j =>
        frameSign i * ((signedDirection dirPerm dirSign dirSign q).1 j *
          T3Corrector.chiS j (framePerm i) p))
  rw [hsum]
  ring

end Corrector

end Bolza.NativeQuarterCovariance

#print axioms Bolza.NativeQuarterCovariance.dirPerm_apply
#print axioms Bolza.NativeQuarterCovariance.dirSign_eq
#print axioms Bolza.NativeQuarterCovariance.frameSign_sq
#print axioms Bolza.NativeQuarterCovariance.coordinates_quarter
#print axioms Bolza.NativeQuarterCovariance.coordinates_quarter_apply
#print axioms Bolza.NativeQuarterCovariance.coordinates_even_pow_quarter
#print axioms Bolza.NativeQuarterCovariance.branch_quarter
#print axioms Bolza.NativeQuarterCovariance.envelope_quarter
#print axioms Bolza.NativeQuarterCovariance.doubletAxis_quarter_one
#print axioms Bolza.NativeQuarterCovariance.tripletAxial_quarter
#print axioms Bolza.NativeQuarterCovariance.tripletAxial_comm
#print axioms Bolza.NativeQuarterCovariance.triplet_quarter_zero
#print axioms Bolza.NativeQuarterCovariance.triplet_quarter_one
#print axioms Bolza.NativeQuarterCovariance.triplet_quarter_two
#print axioms Bolza.NativeQuarterCovariance.chiS_quarter
#print axioms Bolza.NativeQuarterCovariance.correctorValue_quarter
