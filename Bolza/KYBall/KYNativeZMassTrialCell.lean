/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierCellColumns
import Bolza.KYBall.KYNativeZMassTrialCaps
import Bolza.KYBall.KYNativeZFrontierProductSound

/-! Extract from the checked columns the caps that control the mass denominators. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassTrialCell

open KYNativeZFrontierJetCheck (Limits)
open KYNativeZFrontierCellColumns (CellColumns)
open KYNativeZMassTrialCaps (Caps)
open KYNativeZMassAnalytic (shift)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassComplexTrial (klein)
open private turn from Bolza.KYBall.KYNativeZMassSum

theorem caps_of_columns {L : Limits} {z w : ℂ} {X K Y : ℝ} (h : CellColumns L z w)
    (hProduct : ‖z * w‖ ≤ X)
    (hFirst : (L.zAxis.first : ℝ) ≤ K) (hPartner : (L.zAxis.partner : ℝ) ≤ K)
    (hX : (L.xAxis.shift : ℝ) ≤ Y) (hY : (L.yAxis.shift : ℝ) ≤ Y) :
    Caps X K Y z w := by
  have hK₁ : ‖klein z w‖ ≤ (L.zAxis.first : ℝ) := h.zAxis.first
  have hK₂ : ‖klein w z‖ ≤ (L.zAxis.partner : ℝ) := by
    rw [klein, mul_comm w z]
    exact h.zAxis.partner
  have hS₁ : ‖shift z w‖ ≤ (L.xAxis.shift : ℝ) := h.xAxis.2.1
  have hS₂ : ‖shift (turn z) (turnPartner w)‖ ≤ (L.yAxis.shift : ℝ) := h.yAxis.2.1
  exact ⟨hProduct, hK₁.trans hFirst, hK₂.trans hPartner, hS₁.trans hX, hS₂.trans hY⟩

theorem caps_of_check {L : Limits} {c : ℝ} {q t : ℂ}
    {Q T : S33PsiRoundedComplex.ComplexBox} {X K Y : ℝ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hCheck : KYNativeZFrontierJetCheck.check Q T L = true) (hq : Q.Contains q) (ht : T.Contains t)
    (hRad : 0 < (KYNativeZEllipseDisk.radicand q t).re)
    (hE₀ : 0 ≤ L.euler) (hE : L.euler < 1) (hP : 0 ≤ L.product)
    (hZ : KYNativeZFrontierCellColumns.NonnegativeColumnLimits L.zAxis)
    (hFirst : KYNativeZFrontierCellColumns.NonnegativeAxisLimits L.xAxis)
    (hPartner : KYNativeZFrontierCellColumns.NonnegativeAxisLimits L.yAxis)
    (hProd : (L.product : ℝ) ≤ X)
    (hFirstK : (L.zAxis.first : ℝ) ≤ K) (hPartnerK : (L.zAxis.partner : ℝ) ≤ K)
    (hX : (L.xAxis.shift : ℝ) ≤ Y) (hY : (L.yAxis.shift : ℝ) ≤ Y) :
    Caps X K Y (KYNativeZEllipseDisk.diskC c q t) (KYNativeZEllipseDisk.diskC c q (-t)) := by
  have hScale := KYNativeZFrontierProductSound.scale_contains hc
  have hColumns := KYNativeZFrontierCellColumns.columns_of_check hScale hCheck
    hE₀ hE hZ hFirst hPartner hq ht hRad
  have hProduct := KYNativeZFrontierProductSound.product_bound hScale hCheck hE₀ hE hP hq ht hRad
  exact caps_of_columns hColumns (hProduct.trans hProd) hFirstK hPartnerK hX hY

end Bolza.KYBall.KYNativeZMassTrialCell

#print axioms Bolza.KYBall.KYNativeZMassTrialCell.caps_of_columns

#print axioms Bolza.KYBall.KYNativeZMassTrialCell.caps_of_check
