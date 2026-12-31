/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseRootBox
import Bolza.S33PsiCenteredFrontierJetInputs
import Bolza.S33PsiCenteredFrontierJetUnary
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The guarded principal root and its derivative use the same rational boxes. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseRootJet

open Complex Filter
open scoped Topology
open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (realConstant contains_realConstant)
open S33PsiCenteredFrontierJetUnary (unary valid_unary)

def divisor (B : ComplexBox) : ComplexBox := (realConstant 2).mul B.root

def root (S T : ComplexBox) (A : Jet) : Jet :=
  unary S T A A.value.root A.center.root ((realConstant 1).div (divisor A.value))

private theorem root_derivative {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt KYNativeZEllipseDisk.root (1 / (2 * KYNativeZEllipseDisk.root z)) z := by
  let r := KYNativeZEllipseDisk.root z
  have hne := slitPlane_ne_zero hz
  have hsq : r ^ 2 = z := cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  have hr : r ≠ 0 := by
    intro he
    exact hne (by simpa [he] using hsq.symm)
  have hEq : KYNativeZEllipseDisk.root =ᶠ[𝓝 z] (fun w => exp (log w / 2)) := by
    filter_upwards [eventually_ne_nhds hne] with w hw
    rw [KYNativeZEllipseDisk.root, cpow_def_of_ne_zero hw, div_eq_mul_inv]
  have hCoeff : exp (log z / 2) * (z⁻¹ / 2) = 1 / (2 * r) := by
    have hPoint : r = exp (log z / 2) := hEq.self_of_nhds
    rw [← hPoint]
    calc
      r * (z⁻¹ / 2) = r * ((r ^ 2)⁻¹ / 2) := by rw [hsq]
      _ = 1 / (2 * r) := by field_simp [hr] <;> ring
  have h := ((hasDerivAt_log hz).div_const (2 : ℂ)).cexp
  rw [hCoeff] at h
  exact h.congr_of_eventuallyEq hEq

theorem valid_root {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (hV : A.value.RootChecked) (hC : A.center.RootChecked)
    (hD : 0 < (divisor A.value).normSq.lo) :
    Valid S T (fun q t => KYNativeZEllipseDisk.root (f q t)) (root S T A) := by
  unfold root
  refine valid_unary hf (fun _ hz => KYNativeZEllipseRootBox.root_contains hz hV)
    (fun _ hz => KYNativeZEllipseRootBox.root_contains hz hC) ?_
  intro z hz
  have hLo : (0 : ℝ) < (A.value.re.lo : ℝ) := by exact_mod_cast hV.1
  have hSlit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (hLo.trans_le hz.1.1))
  have hOne : (realConstant 1).Contains (1 : ℂ) := by simpa using contains_realConstant 1
  have hTwo : (realConstant 2).Contains (2 : ℂ) := by simpa using contains_realConstant 2
  exact ⟨_, root_derivative hSlit, ComplexBox.contains_div hOne
    (ComplexBox.contains_mul hTwo (KYNativeZEllipseRootBox.root_contains hz hV)) hD⟩

end Bolza.KYBall.KYNativeZEllipseRootJet

#print axioms Bolza.KYBall.KYNativeZEllipseRootJet.valid_root
