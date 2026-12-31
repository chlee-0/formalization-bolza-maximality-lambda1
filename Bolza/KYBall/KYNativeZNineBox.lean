/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassBox

/-! Evaluator definitions for the node boxes.
-/

set_option autoImplicit false

/-! Rational boxes for the nine KY node integrands (96 copies), order F2, m2, n2, alpha, SG, SF, U2, RU2, Q1.
The evaluations use the box operations, disk coordinates and two series in `KYNativeZMassBox`.
-/

namespace Bolza.KYBall.KYNativeZNineBox

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt)
open KYNativeZDiskBox (lengthBox lengthInput onePlusLength rootInput branchBox diskBox diskDenInput)
open KYNativeZGaussSeriesBox (lowerBox upperBox)
open KYNativeZMassColumnBox (columnBox translatedColumnBox translatedDenominator)
open KYNativeZMassBox (sqrtTwo chiBox upsilonInput upsilonBox argBox minusArgBox)

def sub (a b : Interval) : Interval := a.add b.neg

def coefficient (j i : ℕ) : ℚ :=
  (((((OctagonResidualTrial.coefficients[j]?).getD #[])[i]?).getD 0 : ℤ) : ℚ) / 4000000000

/-- Value and derivative of one row in `s - 3/5`. -/
def rowJet : ℕ → (ℕ → Interval) → Interval → Interval × Interval
  | 0, _, _ => (point 0, point 0)
  | n + 1, a, s =>
    let r := rowJet n (fun k => a (k + 1)) s
    ((mul r.1 s).add (a 0), (mul r.2 s).add r.1)

/-- The inner sum with its derivatives in `s` and in `omega`; `n` rows from row `j`. -/
def innerJet : ℕ → ℕ → Interval → Interval → Interval × Interval × Interval
  | 0, _, _, _ => (point 0, point 0, point 0)
  | n + 1, j, s, w =>
    let r := innerJet n (j + 1) s w
    let c := rowJet (27 - 4 * j) (fun i => point (coefficient j i)) s
    ((mul r.1 w).add c.1, (mul r.2.1 w).add c.2, (mul r.2.2 w).add r.1)

/-- `polynomial` with its two partial derivatives. -/
def polynomialJet (S W : Interval) : Interval × Interval × Interval :=
  let r := innerJet 7 0 (sub S (point (3 / 5))) W
  let k := sub (point 2) S
  let l := sub (point 1) S
  let g := (mul l (square k)).add W
  let gs := (mul k (k.add (mul (point 2) l))).neg
  (mul g r.1, (mul gs r.1).add (mul g r.2.1), r.1.add (mul g r.2.2))

/-- One column: `p = e P`, the derivative factor `G` with `R f = sqrt e * G`, and `e`. -/
structure Column where
  p : Interval
  g : ComplexBox
  e : Interval

def column (S X Y E : Interval) : Column :=
  let A := square X
  let B := square Y
  let N := A.add B
  let V := sub (square N) (mul (point 8) (mul A B))
  let P := polynomialJet (mul S N) (mul (square V) (point (1 / 4)))
  let E2 := square E
  let al := sub (mul (mul (point 2) S) (mul E2 P.2.1)) (mul (point (3 / 2)) P.1)
  let be := mul E2 (mul (mul V P.2.2) (point (1 / 2)))
  let g := sub (mul E al) (div (mul (point 4) (mul V be)) ((point 1).add E))
  let b := mul (point 4) be
  ⟨mul E P.1,
    ⟨mul X (g.add (mul b (sub A (mul (point 3) B)))),
      mul Y (sub (mul b (sub (mul (point 3) A) B)) g)⟩, E⟩

/-- `conj (1 - v y)^2 / |1 - v y|^2` for `y = a + i b`, `v = sqrt chi`. -/
def phase (v a b : Interval) : ComplexBox :=
  let D : ComplexBox := ⟨sub (point 1) (mul v a), mul v b⟩
  D.square.scaleBy (div (point 1) D.normSq)

/-- The column at the translated point, with the derivative in the frame of the disk point. -/
def translated (S C V X Y E : Interval) (F : ComplexBox) : Column :=
  let N := translatedDenominator V X
  let c := column S (div (sub X V) N) (div (mul C Y) N) (div (mul C E) N)
  ⟨c.p, c.g.mul F, c.e⟩

def value (c : Column) : Interval := mul c.e (square c.p)
def energy (c : Column) : Interval := mul c.e c.g.normSq
/-- Derivative of the square of the column value. -/
def squareJet (c : Column) : ComplexBox := c.g.scaleBy (mul (point 2) (mul c.e c.p))
def csub (a b : ComplexBox) : ComplexBox := ⟨sub a.re b.re, sub a.im b.im⟩

/-- The factors that the five rows without a derivative need. -/
structure Factors where
  x : Interval
  z : ComplexBox
  h : ComplexBox
  disk : ComplexBox
  kleinX : Interval
  kleinY : Interval
  root : Interval
  density0 : Interval
  density : Interval
  fieldDensity : Interval

def factors (Q T C : Interval) : Factors :=
  let W := argBox Q T
  let H := lowerBox W
  let Z := diskBox Q T C H (upperBox W)
  let x := Z.normSq
  let s := (point 1).add x
  let B := branchBox Q T
  let r := square (sub (point 1) x)
  let h4 := square H.normSq
  let J0 := div (mul (point 192) Q)
    (mul (mul (mul (sqrt ((point 1).add (square T))) (lengthBox Q T)) (onePlusLength Q T))
      (mul C (sqrt (minusArgBox W).normSq)))
  ⟨x, B, H, Z, div (mul (point 2) Z.re) s, div (mul (point 2) Z.im) s, div (sub (point 1) x) s, J0,
    div J0 (mul h4 r), mul (mul (point 2) J0) (mul (mul r h4) (square ((point 1).add B.normSq)))⟩

/-- F2, m2, n2, SF, U2 from the three column squares. -/
def valueRows (t : Factors) (a b c : Interval) : List Interval :=
  let F := (a.add b).add c
  let U := ((square (sub b c)).add (square (sub c a))).add (square (sub a b))
  let third := point (1 / 3)
  [mul t.density (square F), mul (mul t.density F) third, mul t.fieldDensity third, mul t.fieldDensity F,
    mul (mul t.density U) third]

def fiveBox (Q T C : Interval) : List Interval :=
  let t := factors Q T C
  let h := div sqrtTwo (point 2)
  valueRows t (translatedColumnBox sqrtTwo chiBox upsilonBox t.kleinX t.kleinY t.root)
    (translatedColumnBox sqrtTwo chiBox upsilonBox (mul (t.kleinX.add t.kleinY) h)
      (mul (sub t.kleinY t.kleinX) h) t.root)
    (columnBox sqrtTwo t.kleinX t.kleinY t.root)

def nineBox (Q T C : Interval) : List Interval :=
  let t := factors Q T C
  let h := div sqrtTwo (point 2)
  let v := sqrt chiBox
  let a := t.disk.re
  let b := t.disk.im
  let cx := translated sqrtTwo chiBox upsilonBox t.kleinX t.kleinY t.root (phase v a b)
  let cy := translated sqrtTwo chiBox upsilonBox (mul (t.kleinX.add t.kleinY) h)
    (mul (sub t.kleinY t.kleinX) h) t.root
    ((phase v (mul (a.add b) h) (mul (sub b a) h)).mul ⟨h, h.neg⟩)
  let cz := column sqrtTwo t.kleinX t.kleinY t.root
  let z2 := t.z.square
  let phi := (t.h.conjugate.square.scaleBy (div (point 1) t.h.normSq)).square
  let fx := phi.mul ⟨sub z2.re (point 1), z2.im.neg⟩
  let fy := phi.mul ⟨z2.im, (point 1).add z2.re⟩
  let fz := phi.mul ⟨mul (point 2) t.z.re, (mul (point 2) t.z.im).neg⟩
  let ex := sqrt cx.e
  let ey := sqrt cy.e
  let ez := sqrt cz.e
  let ux := squareJet cx
  let uy := squareJet cy
  let uz := squareJet cz
  let dx := csub uy uz
  let dy := csub uz ux
  let dz := csub ux uy
  let third := point (1 / 3)
  let k := mul (mul (point 2) t.density0) third
  let al := ((mul (mul ey ez) (fx.mul (cy.g.mul cz.g)).im).add (mul (mul ez ex) (fy.mul (cz.g.mul cx.g)).im)).add
    (mul (mul ex ey) (fz.mul (cx.g.mul cy.g)).im)
  let q1 := ((mul ex (fx.mul (cx.g.mul dx)).re).add (mul ey (fy.mul (cy.g.mul dy)).re)).add
    (mul ez (fz.mul (cz.g.mul dz)).re)
  match valueRows t (value cx) (value cy) (value cz) with
  | [F2, m2, n2, SF, U2] =>
    [F2, m2, n2, mul k al, mul t.fieldDensity (((energy cx).add (energy cy)).add (energy cz)), SF, U2,
      mul (mul t.density ((dx.normSq.add dy.normSq).add dz.normSq)) third, (mul k q1).neg]
  | _ => []

/-- `SqrtChecked` as a Boolean. -/
def sqrtOk (a : Interval) : Bool :=
  decide (0 ≤ a.lo) && decide (0 ≤ (sqrt a).lo) && decide (0 ≤ (sqrt a).hi) &&
    decide ((sqrt a).lo ^ 2 ≤ a.lo) && decide (a.hi ≤ (sqrt a).hi ^ 2)

def pos (a : Interval) : Bool := decide (0 < a.lo)

/-- Side conditions of `fiveBox`: those of `massInputs`. -/
def fiveSide (Q T C : Interval) : Bool :=
  let W := argBox Q T
  let H := lowerBox W
  let t := factors Q T C
  let h := div sqrtTwo (point 2)
  let R := rootInput T
  let D := diskDenInput Q T C
  let m := (point 1).add (square T)
  let n := (minusArgBox W).normSq
  let r := square (sub (point 1) t.x)
  sqrtOk (point 2) && sqrtOk upsilonInput && sqrtOk (lengthInput Q T) && pos (onePlusLength Q T) &&
    pos R.re && sqrtOk R.normSq && sqrtOk R.rootRadicand && pos R.rootDivisor && sqrtOk D && pos (sqrt D) &&
    pos H.normSq && decide (t.x.hi < 1) && pos ((point 1).add t.x) &&
    pos (translatedDenominator upsilonBox t.kleinX) &&
    pos (translatedDenominator upsilonBox (mul (t.kleinX.add t.kleinY) h)) && sqrtOk m && sqrtOk n &&
    pos (mul (mul (mul (sqrt m) (lengthBox Q T)) (onePlusLength Q T)) (mul C (sqrt n))) &&
    pos (mul (square H.normSq) r)

/-- The other side conditions of `nineBox`: one global root, the two phases, `1 + e` and `sqrt e` of each column. -/
def nineSide (Q T C : Interval) : Bool :=
  let t := factors Q T C
  let h := div sqrtTwo (point 2)
  let v := sqrt chiBox
  let a := t.disk.re
  let b := t.disk.im
  let den := fun a b => ((⟨sub (point 1) (mul v a), mul v b⟩ : ComplexBox)).normSq
  let e := fun X => div (mul chiBox t.root) (translatedDenominator upsilonBox X)
  let ex := e t.kleinX
  let ey := e (mul (t.kleinX.add t.kleinY) h)
  sqrtOk chiBox && pos (den a b) && pos (den (mul (a.add b) h) (mul (sub b a) h)) && pos ex && pos ey &&
    pos t.root && sqrtOk ex && sqrtOk ey && sqrtOk t.root

/-- `s` has the sample numerators with the unit `2^-20`. -/
def inside : List Interval → List (ℤ × ℤ) → Bool
  | [], [] => true
  | b :: l, s :: r => decide ((s.1 : ℚ) / 1048576 ≤ b.lo) && decide (b.hi ≤ (s.2 : ℚ) / 1048576) && inside l r
  | _, _ => false

end Bolza.KYBall.KYNativeZNineBox

#print axioms Bolza.KYBall.KYNativeZNineBox.fiveBox
#print axioms Bolza.KYBall.KYNativeZNineBox.nineBox
