/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxTopComponents
import Bolza.NativeMemberSourceBall

/-! Coefficient admission for the full KY ball. The actual member
construction remains a separate input on the admitted coefficients. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.FamilyPorts.KYCoefficientAdmission

open WPNativeBolzaEvaluation NativeRegionTwoFamily LocalMaxTopComponents
open scoped BigOperators

/-- The native coefficient bound is at most 0.18 throughout the
closed KY parameter ball of radius 0.30. -/
theorem ky_bound (t : ℝ) (ht₀ : 0 ≤ t) (htR : t ≤ 3 / 10)
    (x y : Fin 3 → ℝ) (hu : TraceQuadSlot.sq x + TraceQuadSlot.sq y = 1) :
    T3NativeAnalyticInputsBoundEq.bound (t • T3Corrector.DT x)
      (t • T3Corrector.DT y) ≤ 9 / 50 := by
  have hC : NativeMemberSourceBall.sourceS ≤ (3 / 5 : ℝ) := by
    unfold NativeMemberSourceBall.sourceS
    exact Real.sqrt_le_iff.mpr (by norm_num)
  rw [NativeFamilyDirection.bound_scaled t ht₀,
    NativeFamilyDirection.unit_bound x y hu]
  calc
    _ ≤ t * (3 / 5) :=
      mul_le_mul_of_nonneg_left (NativeMemberSourceBall.csys_le_sourceS.trans hC) ht₀
    _ ≤ (3 / 10) * (3 / 5) := mul_le_mul_of_nonneg_right htR (by norm_num)
    _ = 9 / 50 := by norm_num

/-- Every punctured KY direction, including the outer sphere, lies in
the subunit coefficient domain of the native member provider. -/
theorem ky_family_of_admitted_members (G : Geometry) (hS : S_B)
    (hMembers : ∀ (x y : Fin 3 → ℝ)
      (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1), Nonempty (MemberCover G x y hS hs)) :
    FamilyRealization G hS (3 / 10) := by
  intro t x y ht₀ htR hu
  have hs := (ky_bound t ht₀.le htR x y hu).trans_lt (by norm_num : (9 / 50 : ℝ) < 1)
  exact ⟨hs, hMembers _ _ hs⟩

end Bolza.FamilyPorts.KYCoefficientAdmission

#print axioms Bolza.FamilyPorts.KYCoefficientAdmission.ky_bound
#print axioms Bolza.FamilyPorts.KYCoefficientAdmission.ky_family_of_admitted_members
