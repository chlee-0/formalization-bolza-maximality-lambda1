/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZDerivativeChart
import Bolza.KYBall.KYNativeZDerivativeTrace

/-! The four real integrand formulas on the forward marked square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeChartTrace

open Complex Set KYNativeZDerivativeRows KYNativeZDerivativeChart
open scoped ComplexConjugate

def sgReal (J : ℝ) (z b f : ℂ) : ℝ :=
  J * (2 * normSq f * (1 + normSq b) ^ 2) * (normSq (realX z) + normSq (realY z) + normSq (realZ z))

def ru2Real (J : ℝ) (z : ℂ) : ℝ :=
  J * (normSq (realY2 z - realZ2 z) + normSq (realZ2 z - realX2 z) +
    normSq (realX2 z - realY2 z)) / 3

def q1Real (J : ℝ) (z b f : ℂ) : ℝ :=
  -(2 * J / 3) *
    (fieldX (conj b) (conj f) * realX z * (realY2 z - realZ2 z) +
      fieldY (conj b) (conj f) * realY z * (realZ2 z - realX2 z) +
      fieldZ (conj b) (conj f) * realZ z * (realX2 z - realY2 z)).re

def alphaReal (J : ℝ) (z b f : ℂ) : ℝ :=
  2 * J / 3 *
    (fieldZ (conj b) (conj f) * realX z * realY z +
      fieldX (conj b) (conj f) * realY z * realZ z +
      fieldY (conj b) (conj f) * realZ z * realX z).im

open KYNativeZChart (disk branch)
open Bolza.Ac0060KyNineIntegrands (fieldFactor)

theorem sg_real {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    sg c q t = (sgReal (96 * KYNativeZArea.density c q t) (disk c q t)
      (branch q t) (fieldFactor c q t) : ℂ) :=
  chartRow_real (row := sgC) (realRow := sgReal) (fun J _ b f hz => sgC_real J b f hz) hc hq ht

theorem ru2_real {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ru2 c q t = (ru2Real (96 * KYNativeZArea.density c q t) (disk c q t) : ℂ) :=
  chartRow_real (row := fun J z w _ _ _ _ => ru2C J z w)
    (realRow := fun J z _ _ => ru2Real J z) (fun J _ _ _ hz => ru2C_real J hz) hc hq ht

theorem q1_real {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    q1 c q t = (q1Real (96 * KYNativeZArea.density c q t) (disk c q t)
      (branch q t) (fieldFactor c q t) : ℂ) :=
  chartRow_real (row := q1C) (realRow := q1Real) (fun J _ b f hz => q1C_real J b f hz) hc hq ht

theorem alpha_real {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    alpha c q t = (alphaReal (96 * KYNativeZArea.density c q t) (disk c q t)
      (branch q t) (fieldFactor c q t) : ℂ) :=
  chartRow_real (row := alphaC) (realRow := alphaReal) (fun J _ b f hz => alphaC_real J b f hz) hc hq ht

end Bolza.KYBall.KYNativeZDerivativeChartTrace

#print axioms Bolza.KYBall.KYNativeZDerivativeChartTrace.sg_real
#print axioms Bolza.KYBall.KYNativeZDerivativeChartTrace.ru2_real
#print axioms Bolza.KYBall.KYNativeZDerivativeChartTrace.q1_real
#print axioms Bolza.KYBall.KYNativeZDerivativeChartTrace.alpha_real
