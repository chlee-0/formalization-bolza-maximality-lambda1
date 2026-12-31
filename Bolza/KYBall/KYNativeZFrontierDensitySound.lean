/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierDiskSound

/-! Reciprocal density jet and its exact readout. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierDensitySound

open S33PsiRoundedComplex (ComplexBox point contains_point contains_div contains_mul)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (constant valid_constant)
open S33PsiCenteredFrontierJetAlgebra (mul valid_mul)
open S33PsiCenteredFrontierJetPowers (sub valid_sub)
open KYNativeZEllipseInvJet (inv)
open KYNativeZFrontierGuardSound (valid_root_of_check valid_inv_of_check)
open private scale invC scaleBy square nonzero rootOK root from Bolza.KYBall.KYNativeZFrontierJetCheck
open private valid_scaleBy from Bolza.KYBall.KYNativeZFrontierDiskSound

/-- The density as evaluated, in the order that uses the two Euler denominators. -/
def reciprocalDensity (c : ℝ) (q di a b n w ws h hs x : ℂ) : ℂ :=
  let cut := KYNativeZEllipseDisk.root (1 - w) * KYNativeZEllipseDisk.root (1 - ws)
  let g := h * hs * (1 - x)
  ((q * di) * ((192 / c : ℝ) : ℂ)) *
    (KYNativeZEllipseDisk.root a * KYNativeZEllipseDisk.root b * n * cut * g ^ 2)⁻¹

def densityDenJet (S T : ComplexBox) (A B N W Ws H Hs X : Jet) : Jet :=
  let one := constant 1
  let cut := mul S T (root S T (sub S T one W)) (root S T (sub S T one Ws))
  let g := mul S T (mul S T H Hs) (sub S T one X)
  mul S T (mul S T (mul S T (mul S T (root S T A) (root S T B)) N) cut) (square S T g)

def densityJet (S T : ComplexBox) (Q Di A B N W Ws H Hs X : Jet) : Jet :=
  let c192 := S33PsiRoundedComplex.mul (point 192) invC
  mul S T (scaleBy c192 (mul S T Q Di)) (inv S T (densityDenJet S T A B N W Ws H Hs X))

private theorem contains_massScale {c : ℝ} (hc : scale.Contains c) (hScale : 0 < scale.lo) :
    (S33PsiRoundedComplex.mul (point 192) invC).Contains (192 / c) := by
  have hOne : (point 1).Contains (1 : ℝ) := by simpa only [Rat.cast_one] using contains_point 1
  have hMass : (point 192).Contains (192 : ℝ) := by
    simpa only [Rat.cast_ofNat] using contains_point 192
  simpa only [invC, one_div, div_eq_mul_inv, one_mul] using contains_mul hMass (contains_div hOne hc hScale)

theorem valid_densityJet {S T : ComplexBox} {Q Di A B N W Ws H Hs X : Jet}
    {q di a b n w ws h hs x : ℂ → ℂ → ℂ} {c : ℝ}
    (hc : scale.Contains c) (hScale : 0 < scale.lo)
    (hq : Valid S T q Q) (hdi : Valid S T di Di)
    (ha : Valid S T a A) (hb : Valid S T b B) (hn : Valid S T n N)
    (hw : Valid S T w W) (hws : Valid S T ws Ws)
    (hh : Valid S T h H) (hhs : Valid S T hs Hs) (hx : Valid S T x X)
    (haRoot : rootOK A = true) (hbRoot : rootOK B = true)
    (hwRoot : rootOK (sub S T (constant 1) W) = true)
    (hwsRoot : rootOK (sub S T (constant 1) Ws) = true)
    (hDen : nonzero (densityDenJet S T A B N W Ws H Hs X) = true) :
    Valid S T (fun s t => reciprocalDensity c (q s t) (di s t) (a s t) (b s t)
      (n s t) (w s t) (ws s t) (h s t) (hs s t) (x s t))
      (densityJet S T Q Di A B N W Ws H Hs X) := by
  have hOne : Valid S T (fun _ _ => (1 : ℂ)) (constant 1) := by
    simpa only [Rat.cast_one] using valid_constant S T 1
  have hCut := valid_mul (valid_root_of_check (valid_sub hOne hw) hwRoot)
    (valid_root_of_check (valid_sub hOne hws) hwsRoot)
  have hG := valid_mul (valid_mul hh hhs) (valid_sub hOne hx)
  have hG₂ : Valid S T (fun s t => (h s t * hs s t * (1 - x s t)) ^ 2)
      (square S T (mul S T (mul S T H Hs) (sub S T (constant 1) X))) := by
    simpa only [square, pow_two] using valid_mul hG hG
  have hDenJet := valid_mul (valid_mul (valid_mul
    (valid_mul (valid_root_of_check ha haRoot) (valid_root_of_check hb hbRoot)) hn) hCut) hG₂
  exact valid_mul (valid_scaleBy (contains_massScale hc hScale) (valid_mul hq hdi))
    (valid_inv_of_check hDenJet hDen)

theorem reciprocalDensity_eq_densityC (c : ℝ) (q t : ℂ) :
    let n := KYNativeZEllipseDisk.root (KYNativeZEllipseDisk.radicand q t)
    let w := KYNativeZEllipseDisk.branchC q t ^ 4
    let ws := KYNativeZEllipseDisk.branchC q (-t) ^ 4
    let x := KYNativeZEllipseDisk.diskC c q t * KYNativeZEllipseDisk.diskC c q (-t)
    reciprocalDensity c q (1 + n)⁻¹ (1 + Complex.I * t) (1 + Complex.I * (-t))
      n w ws (KYInverseSchwarzRows.lowerEuler w) (KYInverseSchwarzRows.lowerEuler ws) x =
      KYNativeZEllipseDensity.densityC c q t :=
  (KYNativeZEllipseReciprocalOrder.density_reciprocal_order c q t).symm

end Bolza.KYBall.KYNativeZFrontierDensitySound

#print axioms Bolza.KYBall.KYNativeZFrontierDensitySound.valid_densityJet
#print axioms Bolza.KYBall.KYNativeZFrontierDensitySound.reciprocalDensity_eq_densityC
