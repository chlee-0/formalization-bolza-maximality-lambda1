/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierJetCheck
import Bolza.KYBall.OctagonResidualTrial
import Mathlib.Data.Nat.Choose.Basic

/-! Exact arithmetic for the frontier-to-slice comparisons.
The geometric interpretation of these comparisons uses separate lemmas. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceArithmetic

open KYNativeZFrontierJetCheck (Limits qPlus qMinus tLower tUpper)

structure ColumnCaps where
  radial : ℚ
  quartic : ℚ
  pair : ℚ
  phase : ℚ

structure Merged where
  xy : ColumnCaps
  z : ColumnCaps
  shift : ℚ
  argument : ℚ
  product : ℚ
  density : ℚ

/-- Taking the larger partner limit makes the readout valid under partner exchange. -/
def merge (L : Limits) : Merged :=
  let X := L.xAxis.col
  let Y := L.yAxis.col
  let Z := L.zAxis
  ⟨⟨max X.radial Y.radial, max X.quartic Y.quartic,
      max (max X.first X.partner) (max Y.first Y.partner), max L.xAxis.ratio L.yAxis.ratio⟩,
    ⟨Z.radial, Z.quartic, max Z.first Z.partner, 1⟩,
    max L.xAxis.shift L.yAxis.shift, L.euler, L.product, L.density⟩

structure Column where
  value : ℚ
  radialDeriv : ℚ
  angularDeriv : ℚ
  radialSq : ℚ
  radial : ℚ
  radialPower : ℚ
  inverseShift : ℚ
  angleMotion : ℚ
  trial : ℚ
  trialDeriv : ℚ

structure Field where
  branch : ℚ
  scalar : ℚ
  xy : ℚ
  z : ℚ

structure Sheet where
  xy : Column
  z : Column
  realRadial : ℚ
  field : Field

/-- Bounds in the order F2, m2, n2, alpha, SG, SF, U2, RU2, Q1
from `KYNativeZRuleBudget.rule_budgets`. -/
def qBudget : Fin 9 → ℚ :=
  ![3591000, 3573, 122.2, 36820000, 657300000, 122800, 1798000, 39360000000, 1557000000]

def tBudget : Fin 9 → ℚ :=
  ![27950, 352.5, 214.9, 1302000, 14280000, 17040, 12810, 35860000, 14800000]

def products (J : ℚ) (S : Sheet) : Fin 9 → ℚ :=
  let f := S.xy.trial
  let g := S.xy.trialDeriv
  let F := S.z.trial
  let G := S.z.trialDeriv
  let a := S.field.xy
  let b := S.field.z
  let A := 2 * f ^ 2 + F ^ 2
  let B := 2 * a ^ 2 + b ^ 2
  let C := 2 * g ^ 2 + G ^ 2
  let u := 2 * f * g + 2 * F * G
  ![J * A ^ 2, J * A / 3, J * B / 3, J * (2 * b * g ^ 2 + 4 * a * g * G) / 3,
    J * B * C, J * A * B, J * (2 * (f ^ 2 + F ^ 2) ^ 2 + 4 * f ^ 4) / 3,
    J * (2 * u ^ 2 + 16 * f ^ 2 * g ^ 2) / 3, J * (4 * a * g * u + 8 * b * f * g * G) / 3]

/-- Sum an absolute coefficient table at two nonnegative radii.
The two flags select the coordinate derivatives before the sum. -/
def coefficientSum (table : Array (Array ℚ)) (Y W : ℚ) (ds dw : Bool) : ℚ :=
  (List.range table.size).foldl (fun (total : ℚ) (j : ℕ) =>
    let row := table[j]?.getD #[]
    if dw && j == 0 then total else
      let outer := if dw then (j : ℚ) * W ^ (j - 1) else W ^ j
      total + outer * (List.range row.size).foldl (fun (inner : ℚ) (i : ℕ) =>
        if ds && i == 0 then inner else
          let monomial := if ds then (i : ℚ) * Y ^ (i - 1) else Y ^ i
          inner + |row[i]?.getD 0| * monomial) 0) 0

private def columnComparisons (table : Array (Array ℚ)) (a b : ℚ)
    (L : ColumnCaps) (C : Column) : List Bool :=
  let Y := L.radial
  let W := L.quartic ^ 2 / 4
  [decide (coefficientSum table Y W false false ≤ C.value),
   decide (coefficientSum table Y W true false ≤ C.radialDeriv),
   decide (coefficientSum table Y W false true ≤ C.angularDeriv),
   decide ((1 - C.radialSq) * (if C.radialSq ≤ 1 then 1.4142136 else 1.4142135) ≤ a / b - L.radial),
   decide (C.radialSq ≤ C.radial ^ 2),
   decide (C.radialSq ^ 3 ≤ C.radialPower ^ 4),
   decide (C.radial * (2 * L.pair ^ 3 * (1 + C.radial) + L.pair ^ 5 * C.inverseShift) ≤ C.angleMotion),
   decide (C.radialPower * C.value ≤ C.trial),
   decide (L.phase * C.radialPower *
     (2 * 1.4142136 * C.radialSq * L.pair * C.radialDeriv +
       L.quartic * C.angleMotion * C.angularDeriv / 2 + (3 / 2) * L.pair * C.value) ≤ C.trialDeriv)]

def checks (xyTable zTable : Array (Array ℚ)) (L : Limits) (S : Sheet) (M : Fin 9 → ℚ) : List Bool :=
  let H := merge L
  let F := S.field
  columnComparisons xyTable 17 20 H.xy S.xy ++
  columnComparisons zTable 2 5 H.z S.z ++
  [decide (0 < S.realRadial ∧ 17 / 20 + H.xy.radial ≤ (1 - S.realRadial ^ 2) * 1.4142135),
   decide (2 ≤ S.xy.inverseShift * (1 + S.realRadial)),
   decide (S.z.inverseShift = 1 + H.product),
   decide (H.argument ≤ F.branch ^ 4),
   decide ((1 + H.product) ^ 2 * (1 + H.argument / (28 * (1 - H.argument))) ^ 4 ≤ F.scalar),
   decide (F.scalar * (1 + F.branch ^ 2) ≤ F.xy),
   decide (2 * F.scalar * F.branch ≤ F.z),
   decide (H.shift + H.product < 1)] ++
  List.ofFn (fun i : Fin 9 => decide (products H.density S i ≤ M i))

/-- Coefficients of the literal trial in powers of `s - centre` and omega.
First multiply the side factor in the original variable `s - 3/5`,
then use the binomial expansion to shift the origin. -/
def recentered (centre : ℚ) : Array (Array ℚ) :=
  let old := OctagonResidualTrial.coefficients
  let side : Array ℚ := #[98 / 125, -77 / 25, 16 / 5, -1]
  let original := fun j i : ℕ =>
    let row := old[j]?.getD #[]
    let prev := if j = 0 then #[] else old[j - 1]?.getD #[]
    ((prev[i]?.getD 0 : ℤ) : ℚ) +
      (List.range 4).foldl (fun value k =>
        if k ≤ i then value + side[k]?.getD 0 * ((row[i - k]?.getD 0 : ℤ) : ℚ)
        else value) 0
  ((List.range 8).map fun j =>
    ((List.range (if j = 0 then 30 else 31 - 4 * j)).map fun i =>
      ((List.range (if j = 0 then 30 else 31 - 4 * j)).foldl (fun value k =>
        if i ≤ k then
          value + original j k * (Nat.choose k i : ℚ) * (centre - 3 / 5) ^ (k - i)
        else value) 0) / 4000000000).toArray).toArray

def tableXY := recentered (17 / 20)
def tableZ := recentered (2 / 5)

def rightQ : Sheet :=
  ⟨⟨(161/25), (277/5), 23, (27/40), (411/500), (149/200), (149/100), (34/5), (24/5), 190⟩,
   ⟨(833/100), 180, 635, (107/100), (207/200), (1053/1000), (6/5), (279/100), (439/50), 780⟩,
   (7/20), ⟨(6117/10000), (737/500), (1013/500), (451/250)⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rightQ_checks : (checks tableXY tableZ qPlus rightQ qBudget).all id = true := by
  decide +kernel

def leftQ : Sheet :=
  ⟨⟨(963/100), 101, (188/5), (87/125), (167/200), (763/1000), (38/25), (699/100), (147/20), 359⟩,
   ⟨(42/5), 197, 1590, (57/50), (267/250), (138/125), (111/100), (157/100), (232/25), 694⟩,
   (319/1000), ⟨(3163/10000), (617/500), (679/500), (7807/10000)⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem leftQ_checks : (checks tableXY tableZ qMinus leftQ qBudget).all id = true := by
  decide +kernel

def leftT : Sheet :=
  ⟨⟨(437/100), (309/10), 14, (16/25), (4/5), (179/250), (36/25), (209/50), (313/100), (379/5)⟩,
   ⟨(34/25), (239/100), (54/5), (26/25), (51/50), (103/100), (27/25), (877/1000), (141/100), (143/25)⟩,
   (199/500), ⟨(3163/10000), (1169/1000), (643/500), (1849/2500)⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem leftT_checks : (checks tableXY tableZ tLower leftT tBudget).all id = true := by
  decide +kernel

def rightT : Sheet :=
  ⟨⟨(431/100), 31, (74/5), (647/1000), (161/200), (361/500), (36/25), (211/50), (78/25), (857/10)⟩,
   ⟨(161/100), (57/5), (363/10), (243/250), (493/500), (979/1000), (119/100), (19/4), (79/50), 62⟩,
   (389/1000), ⟨(3731/5000), (151/100), (2351/1000), (1127/500)⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rightT_checks : (checks tableXY tableZ tUpper rightT tBudget).all id = true := by
  decide +kernel

end Bolza.KYBall.KYNativeZSliceArithmetic

#print axioms Bolza.KYBall.KYNativeZSliceArithmetic.rightQ_checks
#print axioms Bolza.KYBall.KYNativeZSliceArithmetic.leftQ_checks
#print axioms Bolza.KYBall.KYNativeZSliceArithmetic.leftT_checks
#print axioms Bolza.KYBall.KYNativeZSliceArithmetic.rightT_checks
