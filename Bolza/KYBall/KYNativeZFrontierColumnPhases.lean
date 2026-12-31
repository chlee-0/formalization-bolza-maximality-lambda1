/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierCellColumns
import Bolza.KYBall.KYNativeZDerivativeTrace

/-! Keep the two phase ratios that are already checked by each translated-axis test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierColumnPhases

open Complex
open scoped ComplexConjugate
open S33PsiRoundedComplex (ComplexBox)
open KYNativeZEllipseDisk (diskC radicand)
open KYNativeZFrontierJetCheck (Limits check)
open KYNativeZFrontierCellColumns (NonnegativeAxisLimits)
open KYNativeZFrontierProductSound (firstDisk partnerDisk valid_disks firstDisk_eq partnerDisk_eq)
open KYNativeZFrontierColumnJets (valid_plus valid_minus valid_turn valid_turnPartner)
open KYNativeZDerivativeRows (Column columnX columnY translatePhase phaseX phaseY turn_norm)
open KYNativeZMassComplex (turnPartner turn_partner)
open private tests from Bolza.KYBall.KYNativeZFrontierCellColumns
open private scale from Bolza.KYBall.KYNativeZFrontierJetCheck
open private turn from Bolza.KYBall.KYNativeZMassSum

structure PhaseBounds (C : Column) (r : ℝ) : Prop where
  phase : ‖C.phase‖ ≤ r
  partner : ‖C.phases‖ ≤ r
  cancel : C.phase * C.phases = 1

set_option maxHeartbeats 2500000 in
theorem phases_of_check {S T : ComplexBox} {L : Limits} {c : ℝ} {q t : ℂ}
    (hc : scale.Contains c) (h : check S T L = true)
    (hE₀ : 0 ≤ L.euler) (hE : L.euler < 1)
    (hX : NonnegativeAxisLimits L.xAxis) (hY : NonnegativeAxisLimits L.yAxis)
    (hq : S.Contains q) (ht : T.Contains t) (hRad : 0 < (radicand q t).re) :
    PhaseBounds (columnX (diskC c q t) (diskC c q (-t))) (L.xAxis.ratio : ℝ) ∧
      PhaseBounds (columnY (diskC c q t) (diskC c q (-t))) (L.yAxis.ratio : ℝ) := by
  obtain ⟨hA, hB⟩ := valid_disks hc h hE₀ hE
  obtain ⟨_, _, hRowX, hRowY⟩ := tests h
  have hp := valid_plus hA hB
  have hm := valid_minus hA hB
  obtain ⟨_, _, _, _, hx, _, _, hxDen, hxPartnerDen⟩ :=
    KYNativeZFrontierAxisSound.axisOK_sound hA hB hp hm
      hX.column.radial hX.column.first hX.column.partner hX.ratio hX.shift hRowX hq ht
  obtain ⟨_, _, _, _, hy, _, _, hyDen, hyPartnerDen⟩ :=
    KYNativeZFrontierAxisSound.axisOK_sound (valid_turn hA) (valid_turnPartner hB) hp hm
      hY.column.radial hY.column.first hY.column.partner hY.ratio hY.shift hRowY hq ht
  have hTurnNorm : ‖turn (1 : ℂ)‖ = 1 := by rw [turn_norm, norm_one]
  have hPartnerNorm : ‖turnPartner (1 : ℂ)‖ = 1 := by
    have h := congrArg norm (turn_partner (1 : ℂ))
    simpa only [map_one, norm_conj, hTurnNorm] using h
  rw [← firstDisk_eq hRad, ← partnerDisk_eq hRad]
  refine ⟨⟨hx.1, hx.2, phaseX hxDen hxPartnerDen⟩, ⟨?_, ?_, phaseY hyDen hyPartnerDen⟩⟩
  · simp only [columnY, norm_mul, hTurnNorm, one_mul]
    exact hy.1
  · simp only [columnY, norm_mul, hPartnerNorm, one_mul]
    exact hy.2

end Bolza.KYBall.KYNativeZFrontierColumnPhases

#print axioms Bolza.KYBall.KYNativeZFrontierColumnPhases.phases_of_check
