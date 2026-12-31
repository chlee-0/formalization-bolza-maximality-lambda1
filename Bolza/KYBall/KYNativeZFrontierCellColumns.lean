/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierColumnJets
import Bolza.KYBall.KYNativeZFrontierProductSound

/-! Interpret the three column tests on the marked disk pair in a checked cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierCellColumns

open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJet (Jet Valid)
open KYNativeZEllipseDisk (diskC radicand)
open KYNativeZFrontierJetCheck (Limits ColumnLimits AxisLimits check)
open KYNativeZFrontierColumnJets (plusJet minusJet zBaseJet zRadialJet valid_plus valid_minus
  valid_turn valid_turnPartner zColumn_sound)
open KYNativeZFrontierProductSound (firstDisk firstDiskJet partnerDisk partnerDiskJet
  valid_disks firstDisk_eq partnerDisk_eq)
open S33PsiCenteredFrontierJetAlgebra (mul)
open private scale nonzero columnOK axisOK turn turnPartner
  from Bolza.KYBall.KYNativeZFrontierJetCheck

private def v : ℂ := (Real.sqrt (Real.sqrt 2 - 1) : ℝ)

structure ColumnBounds (L : ColumnLimits) (centre : ℝ) (r k ks : ℂ) : Prop where
  radial : ‖(Real.sqrt 2 : ℂ) * (1 - r ^ 2) - (centre : ℂ)‖ ≤ (L.radial : ℝ)
  quartic : (‖k‖ ^ 4 + ‖ks‖ ^ 4) / 2 ≤ (L.quartic : ℝ)
  first : ‖k‖ ≤ (L.first : ℝ)
  partner : ‖ks‖ ≤ (L.partner : ℝ)

def middle (L : ColumnLimits) (z w : ℂ) : Prop :=
  ColumnBounds L (2 / 5) ((1 - z * w) / (1 + z * w))
    (2 * z / (1 + z * w)) (2 * w / (1 + z * w))

def translated (L : AxisLimits) (z w product : ℂ) : Prop :=
  let shift := (Real.sqrt 2 : ℂ) * v * (z + w)
  let den := 1 + product - shift
  ColumnBounds L.col (17 / 20) (((Real.sqrt 2 - 1 : ℝ) : ℂ) * ((1 - product) / den))
    ((z - v) * (1 - v * w) * ((Real.sqrt 2 : ℂ) / den))
    ((w - v) * (1 - v * z) * ((Real.sqrt 2 : ℂ) / den)) ∧
    ‖shift‖ ≤ (L.shift : ℝ) ∧ den ≠ 0 ∧ 1 - v * z ≠ 0 ∧ 1 - v * w ≠ 0

structure NonnegativeColumnLimits (L : ColumnLimits) : Prop where
  radial : 0 ≤ L.radial
  first : 0 ≤ L.first
  partner : 0 ≤ L.partner

structure NonnegativeAxisLimits (L : AxisLimits) : Prop where
  column : NonnegativeColumnLimits L.col
  ratio : 0 ≤ L.ratio
  shift : 0 ≤ L.shift

set_option maxHeartbeats 1000000 in
private theorem tests {S T : ComplexBox} {L : Limits}
    (h : check S T L = true) :
    let A := firstDiskJet S T L
    let B := partnerDiskJet S T L
    let P := plusJet S T A B
    let M := minusJet S T A B
    nonzero P = true ∧
      columnOK S T L.zAxis (zRadialJet S T A B)
        (mul S T A (zBaseJet S T A B)) (mul S T B (zBaseJet S T A B)) = true ∧
      axisOK S T L.xAxis A B P M = true ∧
      axisOK S T L.yAxis (turn A) (turnPartner B) P M = true := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPlus, _, _, _, _, _, hZ, hX, hY⟩ := h
  exact ⟨hPlus, hZ, hX, hY⟩

set_option maxHeartbeats 1000000 in
private theorem middle_sound {S T : ComplexBox} {L : ColumnLimits}
    {A B : Jet} {f g : ℂ → ℂ → ℂ} {q t : ℂ}
    (hf : Valid S T f A) (hg : Valid S T g B) (hL : NonnegativeColumnLimits L)
    (hPlus : nonzero (plusJet S T A B) = true)
    (hZ : columnOK S T L (zRadialJet S T A B)
      (mul S T A (zBaseJet S T A B)) (mul S T B (zBaseJet S T A B)) = true)
    (hq : S.Contains q) (ht : T.Contains t) : middle L (f q t) (g q t) := by
  obtain ⟨hr, hquartic, hfirst, hpartner⟩ :=
    zColumn_sound hf hg hPlus hZ hL.radial hL.first hL.partner hq ht
  exact ⟨by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hr,
    hquartic, hfirst, hpartner⟩

set_option maxHeartbeats 1000000 in
private theorem translated_sound {S T : ComplexBox} {L : AxisLimits}
    {A B P M : Jet} {f g product : ℂ → ℂ → ℂ} {q t : ℂ}
    (hf : Valid S T f A) (hg : Valid S T g B)
    (hP : Valid S T (fun s t => 1 + product s t) P)
    (hM : Valid S T (fun s t => 1 - product s t) M)
    (hL : NonnegativeAxisLimits L) (hAxis : axisOK S T L A B P M = true)
    (hq : S.Contains q) (ht : T.Contains t) :
    translated L (f q t) (g q t) (product q t) := by
  obtain ⟨hr, hquartic, hfirst, hpartner, _, hShift, hDen, hfDen, hgDen⟩ :=
    KYNativeZFrontierAxisSound.axisOK_sound hf hg hP hM
      hL.column.radial hL.column.first hL.column.partner hL.ratio hL.shift hAxis hq ht
  unfold translated v
  dsimp only
  exact ⟨⟨by simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hr,
    hquartic, hfirst, hpartner⟩, hShift, hDen, hfDen, hgDen⟩

structure CellColumns (L : Limits) (z w : ℂ) : Prop where
  zAxis : middle L.zAxis z w
  xAxis : translated L.xAxis z w (z * w)
  yAxis : translated L.yAxis (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * z)
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * w) (z * w)

set_option maxHeartbeats 1600000 in
private theorem columns_of_valid_pair {S T : ComplexBox} {L : Limits}
    {A B : Jet} {f g : ℂ → ℂ → ℂ} {q t : ℂ}
    (hA : Valid S T f A) (hB : Valid S T g B)
    (hPlus : nonzero (plusJet S T A B) = true)
    (hMid : columnOK S T L.zAxis (zRadialJet S T A B)
      (mul S T A (zBaseJet S T A B)) (mul S T B (zBaseJet S T A B)) = true)
    (hRowX : axisOK S T L.xAxis A B (plusJet S T A B) (minusJet S T A B) = true)
    (hRowY : axisOK S T L.yAxis (turn A) (turnPartner B)
      (plusJet S T A B) (minusJet S T A B) = true)
    (hZ : NonnegativeColumnLimits L.zAxis)
    (hX : NonnegativeAxisLimits L.xAxis) (hY : NonnegativeAxisLimits L.yAxis)
    (hq : S.Contains q) (ht : T.Contains t) : CellColumns L (f q t) (g q t) := by
  let product (s t : ℂ) := f s t * g s t
  have hP : Valid S T (fun s t => 1 + product s t) (plusJet S T A B) :=
    valid_plus hA hB
  have hM : Valid S T (fun s t => 1 - product s t) (minusJet S T A B) :=
    valid_minus hA hB
  refine ⟨middle_sound hA hB hZ hPlus hMid hq ht, ?_, ?_⟩
  · exact translated_sound (f := f) (g := g) (product := product)
      (A := A) (B := B) (P := plusJet S T A B) (M := minusJet S T A B)
      hA hB hP hM hX hRowX hq ht
  · let rotate (s t : ℂ) := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) * f s t
    let rotatePartner (s t : ℂ) := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * g s t
    have hf : Valid S T rotate (turn A) := valid_turn hA
    have hg : Valid S T rotatePartner (turnPartner B) := valid_turnPartner hB
    exact translated_sound (f := rotate) (g := rotatePartner) (product := product)
      (A := turn A) (B := turnPartner B) (P := plusJet S T A B) (M := minusJet S T A B)
      hf hg hP hM hY hRowY hq ht

set_option maxHeartbeats 6000000 in
theorem columns_of_check {S T : ComplexBox} {L : Limits} {c : ℝ} {q t : ℂ}
    (hc : scale.Contains c) (h : check S T L = true)
    (hE₀ : 0 ≤ L.euler) (hE : L.euler < 1)
    (hZ : NonnegativeColumnLimits L.zAxis)
    (hX : NonnegativeAxisLimits L.xAxis) (hY : NonnegativeAxisLimits L.yAxis)
    (hq : S.Contains q) (ht : T.Contains t) (hRad : 0 < (radicand q t).re) :
    CellColumns L (diskC c q t) (diskC c q (-t)) := by
  obtain ⟨hA, hB⟩ := valid_disks hc h hE₀ hE
  obtain ⟨hPlus, hMid, hRowX, hRowY⟩ := tests h
  have hColumns : CellColumns L (firstDisk c q t) (partnerDisk c q t) :=
    columns_of_valid_pair (S := S) (T := T) (L := L)
      (A := firstDiskJet S T L) (B := partnerDiskJet S T L)
      (f := firstDisk c) (g := partnerDisk c)
      hA hB hPlus hMid hRowX hRowY hZ hX hY hq ht
  rw [firstDisk_eq hRad, partnerDisk_eq hRad] at hColumns
  exact hColumns

end Bolza.KYBall.KYNativeZFrontierCellColumns

#print axioms Bolza.KYBall.KYNativeZFrontierCellColumns.columns_of_check
