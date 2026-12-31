/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineValueAnalytic

/-! Real traces of the derivative-free rows at the native disk coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineValueAnalytic

open Complex Set
open scoped ComplexConjugate
open KYNativeZMassComplex (turnPartner turn_partner translate_conj)
open KYNativeZMassComplexTrial (squareTrial squareTrial_real)
open private diskTrial translate turn from Bolza.KYBall.KYNativeZMassSum
open private translate_in_disk from Bolza.KYBall.KYNativeZMassComplex

theorem trialColumns_real {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := KYNativeZChart.disk c q t
    trialColumns c q t = (((diskTrial (translate z) ^ 2 : ℝ) : ℂ),
      ((diskTrial (translate (turn z)) ^ 2 : ℝ) : ℂ), ((diskTrial z ^ 2 : ℝ) : ℂ)) := by
  let z := KYNativeZChart.disk c q t
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  have hz : ‖z‖ < 1 := (KYNativeZDiskUniform.disk_norm_le hc hq ht).trans_lt (by norm_num)
  have ht' : ‖turn z‖ < 1 := (KYNativeZMassRealGeometry.turned_klein z).1.trans_lt hz
  change trialColumns c q t = (((diskTrial (translate z) ^ 2 : ℝ) : ℂ),
    ((diskTrial (translate (turn z)) ^ 2 : ℝ) : ℂ), ((diskTrial z ^ 2 : ℝ) : ℂ))
  unfold trialColumns
  rw [KYNativeZEllipseTrace.disk_real hc₀, KYNativeZEllipseTrace.disk_partner hc₀ hq ht]
  change (squareTrial (translate z) (translate (conj z)),
    squareTrial (translate (turn z)) (translate (turnPartner (conj z))),
    squareTrial z (conj z)) = _
  rw [turn_partner z, translate_conj z, translate_conj (turn z),
    squareTrial_real _ (translate_in_disk hz), squareTrial_real _ (translate_in_disk ht'),
    squareTrial_real _ hz]
  rfl

theorem valueRows_real {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (n2 : ℝ) :
    let z := KYNativeZChart.disk c q t
    let a := diskTrial (translate z) ^ 2
    let b := diskTrial (translate (turn z)) ^ 2
    let d := diskTrial z ^ 2
    let J := 96 * KYNativeZArea.density c q t
    f2C c q t = ((J * (a + b + d) ^ 2 : ℝ) : ℂ) ∧
    sfC n2 c q t = ((3 * n2 * (a + b + d) : ℝ) : ℂ) ∧
    u2C c q t = ((J * ((b - d) ^ 2 + (d - a) ^ 2 + (a - b) ^ 2) / 3 : ℝ) : ℂ) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  dsimp only [f2C, sfC, u2C]
  rw [trialColumns_real hc hq ht, KYNativeZEllipseDensity.density_real hc₀ hq ht]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

end Bolza.KYBall.KYNativeZNineValueAnalytic

#print axioms Bolza.KYBall.KYNativeZNineValueAnalytic.trialColumns_real
#print axioms Bolza.KYBall.KYNativeZNineValueAnalytic.valueRows_real
