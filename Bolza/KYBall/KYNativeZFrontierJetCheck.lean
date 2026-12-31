/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseEulerJet
import Bolza.KYBall.KYNativeZEllipseInvJet
import Bolza.S33PsiCenteredFrontierJetAlgebra
import Bolza.S33PsiCenteredFrontierJetImaginary
import Bolza.S33PsiCenteredFrontierJetPowers

/-! Rational tests of the exported KY frontier limits. The evaluator follows
the six-term, repeated-square, reciprocal order of the frontier cover. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierJetCheck

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point sqrt SqrtChecked)
open S33PsiDyadicRounding (roundOut)
open S33PsiCenteredFrontierJet (Jet)
open S33PsiCenteredFrontierJetInputs (constant firstInput secondInput realConstant)
open S33PsiCenteredFrontierJetAlgebra (add mul)
open S33PsiCenteredFrontierJetImaginary (mulI)
open S33PsiCenteredFrontierJetPowers (neg sub)
open S33PsiCenteredFrontierJetUnary (unary)
open S33PsiCenteredCartesian (centeredBox)
open KYNativeZEllipseInvJet (inv)

structure ColumnLimits where
  radial : ℚ
  quartic : ℚ
  first : ℚ
  partner : ℚ

structure AxisLimits where
  col : ColumnLimits
  ratio : ℚ
  shift : ℚ

structure Limits where
  xAxis : AxisLimits
  yAxis : AxisLimits
  zAxis : ColumnLimits
  euler : ℚ
  product : ℚ
  density : ℚ

def qPlus : Limits :=
  ⟨⟨⟨0.39, 0.65, 1.10, 0.95⟩, 1.27, 0.79⟩,
   ⟨⟨0.31, 0.76, 0.95, 1.14⟩, 1.33, 0.79⟩, ⟨0.49, 0.32, 0.82, 0.82⟩, 0.14, 0.20, 31⟩

def qMinus : Limits :=
  ⟨⟨⟨0.42, 0.84, 1.10, 1.04⟩, 1.27, 0.59⟩,
   ⟨⟨0.42, 0.84, 1.04, 1.14⟩, 1.33, 0.59⟩, ⟨0.59, 0.15, 0.67, 0.68⟩, 0.01, 0.11, 25⟩

def tLower : Limits :=
  ⟨⟨⟨0.33, 0.76, 1.01, 1.01⟩, 1.24, 0.47⟩,
   ⟨⟨0.34, 0.76, 1.01, 1.01⟩, 1.19, 0.50⟩, ⟨0.45, 0.06, 0.54, 0.58⟩, 0.01, 0.08, 22⟩

def tUpper : Limits :=
  ⟨⟨⟨0.35, 0.53, 0.98, 0.91⟩, 1.39, 0.78⟩,
   ⟨⟨0.30, 0.69, 1.01, 1.00⟩, 1.25, 0.80⟩, ⟨0.36, 0.35, 0.81, 0.98⟩, 0.31, 0.19, 38⟩

private def realInterval (lo hi : ℚ) : Interval := roundOut ⟨lo, hi⟩
private def sqrtTwo : Interval := sqrt (point 2)
private def chi : Interval := sqrtTwo.add (point 1).neg
private def v : Interval := sqrt chi
private def scale : Interval := realInterval (3125365948503 / 10^12) (3125365953051 / 10^12)
private def invC : Interval := S33PsiRoundedComplex.div (point 1) scale
private def invSqrtTwo : Interval := S33PsiRoundedComplex.div sqrtTwo (point 2)

private def intervalConstant (I : Interval) : Jet :=
  ⟨⟨I, point 0⟩, ⟨I, point 0⟩, realConstant 0, realConstant 0⟩

private def linear (f : ComplexBox → ComplexBox) (a : Jet) : Jet :=
  ⟨f a.value, f a.center, f a.first, f a.second⟩

private def scaleBy (r : Interval) : Jet → Jet := linear (fun z => z.scaleBy r)

private def turn : Jet → Jet :=
  linear fun z => (⟨z.re.add z.im, z.im.add z.re.neg⟩ : ComplexBox).scaleBy invSqrtTwo

private def turnPartner : Jet → Jet :=
  linear fun z => (⟨z.re.add z.im.neg, z.im.add z.re⟩ : ComplexBox).scaleBy invSqrtTwo

private def square (S T : ComplexBox) (a : Jet) : Jet := mul S T a a

private def rootDivisor (a : ComplexBox) : ComplexBox := (realConstant 2).mul a.root

private def root (S T : ComplexBox) (a : Jet) : Jet :=
  unary S T a a.value.root a.center.root ((realConstant 1).div (rootDivisor a.value))

private def sqrtOK (a : Interval) : Bool :=
  letI : Decidable (SqrtChecked a) := by unfold SqrtChecked; infer_instance
  decide (SqrtChecked a)

private def rootOK (a : Jet) : Bool :=
  let check (b : ComplexBox) :=
    decide (0 < b.re.lo) &&
    sqrtOK b.normSq && sqrtOK b.rootRadicand && decide (0 < b.rootDivisor.lo)
  check a.value && check a.center && decide (0 < (rootDivisor a.value).normSq.lo)

private def nonzero (a : Jet) : Bool :=
  decide (0 < a.value.normSq.lo) && decide (0 < a.center.normSq.lo)

private def eulerOK (r : ℚ) (a : Jet) : Bool :=
  decide (a.value.normSq.hi ≤ r ^ 2) && decide (a.center.normSq.hi ≤ r ^ 2)

private def cap (S T : ComplexBox) (a : Jet) : ℚ :=
  (centeredBox S T a.center a.first a.second).normSq.hi

private def columnOK (S T : ComplexBox) (L : ColumnLimits) (radial k ks : Jet) : Bool :=
  let a := cap S T k
  let b := cap S T ks
  decide (cap S T radial ≤ L.radial ^ 2) && decide (a ≤ L.first ^ 2) &&
    decide (b ≤ L.partner ^ 2) && decide (a ^ 2 + b ^ 2 ≤ 2 * L.quartic)

private def axisOK (S T : ComplexBox) (L : AxisLimits) (g gs plus minus : Jet) : Bool :=
  let one := constant 1
  let ag := sub S T one (scaleBy v g)
  let aStar := sub S T one (scaleBy v gs)
  let s := scaleBy (S33PsiRoundedComplex.mul sqrtTwo v) (add S T g gs)
  let den := sub S T plus s
  let d := inv S T den
  let r := scaleBy chi (mul S T minus d)
  let radial := sub S T (scaleBy sqrtTwo (sub S T one (square S T r))) (constant (17 / 20))
  let base := scaleBy sqrtTwo d
  let k := mul S T (mul S T (sub S T g (intervalConstant v)) aStar) base
  let ks := mul S T (mul S T (sub S T gs (intervalConstant v)) ag) base
  nonzero den && nonzero ag && nonzero aStar &&
    columnOK S T L.col radial k ks &&
    decide (cap S T (mul S T aStar (inv S T ag)) ≤ L.ratio ^ 2) &&
    decide (cap S T (mul S T ag (inv S T aStar)) ≤ L.ratio ^ 2) &&
    decide (cap S T s ≤ L.shift ^ 2)

def check (S T : ComplexBox) (L : Limits) : Bool :=
  let q := firstInput S
  let t := secondInput T
  let one := constant 1
  let a := add S T (mulI t) one
  let b := add S T (neg (mulI t)) one
  let p := square S T q
  let radicand := add S T (mul S T (square S T p) (add S T (square S T t) one)) one
  let n := root S T radicand
  let d := add S T n one
  let di := inv S T d
  let f := mul S T p di
  let w := square S T (square S T (mul S T f a))
  let ws := square S T (square S T (mul S T f b))
  let h := KYNativeZEllipseEulerJet.lower L.euler S T w
  let hs := KYNativeZEllipseEulerJet.lower L.euler S T ws
  let y := scaleBy (sqrt invC) (mul S T q (root S T di))
  let e := mul S T (mul S T y (root S T a))
    (mul S T (KYNativeZEllipseEulerJet.upper L.euler S T w) (inv S T h))
  let es := mul S T (mul S T y (root S T b))
    (mul S T (KYNativeZEllipseEulerJet.upper L.euler S T ws) (inv S T hs))
  let x := mul S T e es
  let plus := add S T x one
  let minus := sub S T one x
  let ag := sub S T one w
  let aStar := sub S T one ws
  let cut := mul S T (root S T ag) (root S T aStar)
  let g := mul S T (mul S T h hs) minus
  let den := mul S T (mul S T (mul S T (mul S T (root S T a) (root S T b)) n) cut) (square S T g)
  let c192 := S33PsiRoundedComplex.mul (point 192) invC
  let density := mul S T (scaleBy c192 (mul S T q di)) (inv S T den)
  let k := linear (fun z => z.add z) (inv S T plus)
  let radial := sub S T (scaleBy sqrtTwo (mul S T x (square S T k))) (constant (2 / 5))
  sqrtOK (point 2) && sqrtOK chi && decide (0 < scale.lo) && sqrtOK invC &&
    rootOK a && rootOK b && rootOK radicand && rootOK di && rootOK ag && rootOK aStar &&
    nonzero d && nonzero h && nonzero hs && nonzero plus && nonzero den &&
    eulerOK L.euler w && eulerOK L.euler ws &&
    decide (cap S T x ≤ L.product ^ 2) && decide (cap S T density ≤ L.density ^ 2) &&
    columnOK S T L.zAxis radial (mul S T e k) (mul S T es k) &&
    axisOK S T L.xAxis e es plus minus && axisOK S T L.yAxis (turn e) (turnPartner es) plus minus

def arcBox (rho : ℚ) (positive : Bool) (lo hi : ℚ) : ComplexBox :=
  let c (u : ℚ) := (1 - u ^ 2) / (1 + u ^ 2)
  let s (u : ℚ) := 2 * u / (1 + u ^ 2)
  let a := (rho + rho⁻¹) / 4
  let b := (rho - rho⁻¹) / 4
  let xl := if positive then 1 / 2 + a * c hi else 1 / 2 - a * c lo
  let xu := if positive then 1 / 2 + a * c lo else 1 / 2 - a * c hi
  ⟨realInterval xl xu, realInterval (b * s lo) (b * s hi)⟩

def realBox (lo hi : ℚ) : ComplexBox := ⟨realInterval lo hi, point 0⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem q_plus_first_leaf : check (arcBox 2 true 0 (1 / 32)) (realBox 0 (1 / 8)) qPlus = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem t_upper_first_leaf : check (realBox (1 / 2) (9 / 16)) (arcBox 3 true 0 (1 / 8)) tUpper = true := by
  decide +kernel

end Bolza.KYBall.KYNativeZFrontierJetCheck

#print axioms Bolza.KYBall.KYNativeZFrontierJetCheck.q_plus_first_leaf
#print axioms Bolza.KYBall.KYNativeZFrontierJetCheck.t_upper_first_leaf
