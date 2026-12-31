/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Set.Defs

namespace Bolza.Gendulphe.Prop31.Certificate

def cutoff : ℚ := 467 / 100

def tanhFloor : ℚ := 923 / 1000

/-- Taylor polynomial for the exponential through degree eight. -/
def expPoly {F : Type*} [Field F] (x : F) : F :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320

def expLo (x : ℚ) : ℚ := expPoly (x / 2) ^ 2

def expHi (x : ℚ) : ℚ := (expPoly (x / 2) + 1 / 100000) ^ 2

def sinhLo (x : ℚ) : ℚ := (expLo x - 1 / expLo x) / 2

def sinhHi (x : ℚ) : ℚ := (expHi x - 1 / expHi x) / 2

def coshLo (x : ℚ) : ℚ := (expLo x + 1 / expHi x) / 2

def coshHi (x : ℚ) : ℚ := (expHi x + 1 / expLo x) / 2

def tanhLo (x : ℚ) : ℚ := sinhLo x / coshHi x

/-- The fields are rational endpoints or one-sided bounds in sinh/cosh coordinates.
`h` denotes the half-length of the dual of the second torus systole.
`j` denotes the half-length of the dual of the second torus second systole. -/
structure Cert where
  rLo : ℚ
  rHi : ℚ
  cLo : ℚ
  cHi : ℚ
  bS1 : ℚ
  bS2 : ℚ
  bC : ℚ
  hLo : ℚ
  hHi : ℚ
  hLoC : ℚ
  hHiCLo : ℚ
  hHiC : ℚ
  muLo : ℚ
  aT : ℚ
  aC : ℚ
  betaU : ℚ
  jU : ℚ
  jC : ℚ
  deriving Repr

def Cert.bS (t : Cert) : ℚ := min t.bS1 t.bS2
def Cert.aU (t : Cert) : ℚ := min t.aT t.aC
def Cert.torusHi (t : Cert) : ℚ := coshHi (2 * t.cHi / 3) + 1 / 2
def Cert.alphaLo (t : Cert) : ℚ := t.hLo * sinhLo t.cLo
def Cert.alphaHi (t : Cert) : ℚ := min (t.hHi * sinhHi t.cHi) t.torusHi
def Cert.twist (t : Cert) : ℚ := 4 * t.cHi / 3 - t.muLo

def Domain (t : Cert) : Prop :=
  0 ≤ t.rLo ∧ t.rLo ≤ t.rHi ∧ t.rHi ≤ 2 ∧
  0 < t.cLo ∧ t.cLo ≤ t.cHi ∧ t.cHi ≤ 2 ∧
  0 ≤ t.muLo ∧ t.muLo ≤ t.cHi ∧ 0 ≤ t.twist ∧ t.twist ≤ 2

def Step1 (t : Cert) : Prop :=
  (t.cLo ≤ 1111 / 1000 ∨ coshHi t.cLo ≤ tanhFloor * sinhLo t.rLo) ∧
  sinhHi t.rHi ≤ coshLo t.cHi ∧
  0 < sinhLo t.cLo ∧ 0 < tanhLo t.cLo ∧ 0 < sinhLo (t.cLo / 3)

def Step2 (t : Cert) : Prop :=
  0 ≤ t.bS1 ∧ 0 ≤ t.bS2 ∧ 0 ≤ t.bC ∧
  36 / 25 ≤ t.bS1 * sinhLo t.cLo ∧
  1 ≤ (1 + t.bS2 ^ 2) * (tanhFloor * tanhLo t.cLo) ^ 2 ∧
  1 + t.bS ^ 2 ≤ t.bC ^ 2

def Step3 (t : Cert) : Prop :=
  t.torusHi < cutoff ∧ 0 < t.hLo ∧ t.hLo ≤ t.hHi ∧
  0 ≤ t.hLoC ∧ 1 + t.hLo ^ 2 ≤ t.hLoC ^ 2 ∧
  0 ≤ t.hHiCLo ∧ t.hHiCLo ^ 2 ≤ 1 + t.hHi ^ 2 ∧
  t.bC * coshHi t.cHi * t.hLoC + t.bS * t.hLo < cutoff ∧
  cutoff ≤ t.bC * coshHi t.cHi * t.hHiCLo + t.bS * t.hHi ∧
  1 ≤ 2 * sinhLo (t.cLo / 3) * t.hHi

def Step4 (t : Cert) : Prop :=
  0 ≤ t.hHiC ∧ 1 + t.hHi ^ 2 ≤ t.hHiC ^ 2 ∧
  t.bC * t.hHiC * coshHi t.muLo + t.bS * t.hHi < cutoff ∧
  cutoff ≤ t.bC * t.hHiC * coshLo t.cHi + t.bS * t.hHi

def Step6 (t : Cert) : Prop :=
  1 < t.alphaLo ∧ 0 ≤ t.aT ∧ 0 ≤ t.aC ∧
  let q := (1 + t.hLo ^ 2) * (tanhLo t.cLo) ^ 2
  1 < q ∧ q ≤ t.aT ^ 2 * (q - 1) ∧
  t.alphaLo ^ 2 * (1 + t.hLo ^ 2) ≤ t.aC ^ 2 * (t.alphaLo ^ 2 - 1) * t.hLo ^ 2

def Step7 (t : Cert) : Prop :=
  0 ≤ t.betaU ∧ (t.alphaHi + 1) / 2 * t.aU ^ 2 ≤ t.betaU ^ 2 ∧ t.betaU ≤ 457 / 100

def Step8 (t : Cert) : Prop :=
  0 ≤ t.jU ∧ 0 ≤ t.jC ∧ t.betaU ≤ t.jU * sinhLo t.cLo ∧ 1 + t.jU ^ 2 ≤ t.jC ^ 2

def Step9 (t : Cert) : Prop :=
  t.bC * t.jC * coshHi t.twist + t.bS * t.jU ≤ 457 / 100

def Valid (t : Cert) : Prop :=
  Domain t ∧ Step1 t ∧ Step2 t ∧ Step3 t ∧ Step4 t ∧
  Step6 t ∧ Step7 t ∧ Step8 t ∧ Step9 t

instance validDecidable (t : Cert) : Decidable (Valid t) := by
  unfold Valid Domain Step1 Step2 Step3 Step4 Step6 Step7 Step8 Step9
  infer_instance

def check (t : Cert) : Bool := decide (Valid t)

theorem valid_of_check (t : Cert) (h : check t = true) : Valid t :=
  of_decide_eq_true h

/-- A checked row contains the specified real parameter. -/
def Covered (r : ℝ) : Prop :=
  ∃ t : Cert, check t = true ∧ (t.rLo : ℝ) ≤ r ∧ r ≤ (t.rHi : ℝ)

def Covers (lo hi : ℚ) : Prop :=
  ∀ r ∈ Set.Icc (lo : ℝ) (hi : ℝ), Covered r

theorem covers_row (t : Cert) (h : check t = true) : Covers t.rLo t.rHi :=
  fun r hr => ⟨t, h, hr.1, hr.2⟩

theorem covers_join {lo mid hi : ℚ} (left : Covers lo mid) (right : Covers mid hi) :
    Covers lo hi := by
  intro r hr
  rcases le_total r (mid : ℝ) with hm | hm
  · exact left r ⟨hr.1, hm⟩
  · exact right r ⟨hm, hr.2⟩

end Bolza.Gendulphe.Prop31.Certificate
