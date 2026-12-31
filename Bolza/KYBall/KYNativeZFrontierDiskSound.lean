/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierGuardSound
import Bolza.KYBall.KYNativeZEllipseLinearJet
import Bolza.KYBall.KYNativeZEllipseReciprocalOrder
import Bolza.KYBall.KYNativeZFrontierCaps

/-! Read the direct disk coordinate from the checked reciprocal jet. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierDiskSound

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point contains_point contains_div contains_sqrt sqrt)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetAlgebra (mul valid_mul)
open KYNativeZEllipseInvJet (inv)
open KYNativeZEllipseEulerJet (lower upper)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open KYNativeZFrontierGuardSound (valid_root_of_check valid_inv_of_check valid_euler_of_check)
open private scale invC sqrtOK scaleBy linear nonzero rootOK eulerOK root cap
  from Bolza.KYBall.KYNativeZFrontierJetCheck

/-- The square root of the reciprocal of the same marked scale used by the evaluator. -/
private theorem contains_sqrtInv {c : ℝ} (hc : scale.Contains c)
    (hScale : 0 < scale.lo) (hInv : sqrtOK invC = true) :
    (sqrt invC).Contains (Real.sqrt c⁻¹) := by
  have hOne : (point 1).Contains (1 : ℝ) := by
    simpa only [Rat.cast_one] using contains_point 1
  have hRec : invC.Contains c⁻¹ := by
    simpa only [invC, one_div] using contains_div hOne hc hScale
  letI : Decidable (S33PsiRoundedComplex.SqrtChecked invC) := by
    unfold S33PsiRoundedComplex.SqrtChecked
    infer_instance
  have hChecked : S33PsiRoundedComplex.SqrtChecked invC := of_decide_eq_true hInv
  exact contains_sqrt hRec hChecked

private theorem valid_scaleBy {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    {I : Interval} {x : ℝ} (hx : I.Contains x) (hf : Valid S T f A) :
    Valid S T (fun s t => f s t * (x : ℂ)) (scaleBy I A) := by
  simpa only [scaleBy, linear, KYNativeZEllipseLinearJet.linear] using
    KYNativeZEllipseLinearJet.valid_linear (mapBox := fun z => z.scaleBy I)
      (c := (x : ℂ)) (fun hz => ComplexBox.contains_scaleBy hz hx) hf

/-- The disk formula in the evaluator's reciprocal operation order. -/
def reciprocalDisk (c : ℝ) (q a di w : ℂ) : ℂ :=
  ((q * KYNativeZEllipseDisk.root di) * (Real.sqrt c⁻¹ : ℂ)) *
    KYNativeZEllipseDisk.root a * (upperEuler w * (lowerEuler w)⁻¹)

/-- The operation order is the one used in the frontier check, for either partner. -/
def diskJet (r : ℚ) (S T : ComplexBox) (Q A Di W : Jet) : Jet :=
  let y := scaleBy (sqrt invC) (mul S T Q (root S T Di))
  mul S T (mul S T y (root S T A)) (mul S T (upper r S T W) (inv S T (lower r S T W)))

theorem valid_diskJet {S T : ComplexBox} {Q A Di W : Jet}
    {q a di w : ℂ → ℂ → ℂ} {c : ℝ} {r : ℚ}
    (hc : scale.Contains c) (hScale : 0 < scale.lo) (hInv : sqrtOK invC = true)
    (hq : Valid S T q Q) (ha : Valid S T a A) (hdi : Valid S T di Di) (hw : Valid S T w W)
    (haRoot : rootOK A = true) (hdiRoot : rootOK Di = true)
    (hr₀ : 0 ≤ r) (hr : r < 1) (hwOK : eulerOK r W = true)
    (hLower : nonzero (lower r S T W) = true) :
    Valid S T (fun s t => reciprocalDisk c (q s t) (a s t) (di s t) (w s t))
      (diskJet r S T Q A Di W) := by
  obtain ⟨hL, hU⟩ := valid_euler_of_check hr₀ hr hw hwOK
  have hY := valid_scaleBy (contains_sqrtInv hc hScale hInv)
    (valid_mul hq (valid_root_of_check hdi hdiRoot))
  exact valid_mul (valid_mul hY (valid_root_of_check ha haRoot))
    (valid_mul hU (valid_inv_of_check hL hLower))

theorem reciprocalDisk_eq_diskC (c : ℝ) (q t : ℂ)
    (hRad : 0 < (KYNativeZEllipseDisk.radicand q t).re) :
    let di := (1 + KYNativeZEllipseDisk.root (KYNativeZEllipseDisk.radicand q t))⁻¹
    let w := KYNativeZEllipseDisk.branchC q t ^ 4
    reciprocalDisk c q (1 + Complex.I * t) di w = KYNativeZEllipseDisk.diskC c q t :=
  (KYNativeZEllipseReciprocalOrder.disk_reciprocal_order c q t hRad).symm

end Bolza.KYBall.KYNativeZFrontierDiskSound

#print axioms Bolza.KYBall.KYNativeZFrontierDiskSound.valid_diskJet
#print axioms Bolza.KYBall.KYNativeZFrontierDiskSound.reciprocalDisk_eq_diskC
