/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierJetCheck
import Bolza.KYBall.KYNativeZEllipseLinearJet
import Bolza.KYBall.KYNativeZFrontierCaps

/-! Soundness of the translated-axis tests at the frontier evaluator's operation order. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierAxisSound

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point contains_point contains_sqrt SqrtChecked)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (constant valid_constant)
open S33PsiCenteredFrontierJetAlgebra (mul add valid_mul valid_add)
open S33PsiCenteredFrontierJetPowers (sub valid_sub)
open KYNativeZEllipseInvJet (inv valid_inv)
open KYNativeZFrontierJetCheck (AxisLimits ColumnLimits)

open private axisOK columnOK cap nonzero linear scaleBy intervalConstant square sqrtTwo chi v
  from Bolza.KYBall.KYNativeZFrontierJetCheck

private theorem contains_sqrtTwo : sqrtTwo.Contains (Real.sqrt 2) := by
  have hTwo : (point 2).Contains (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using contains_point 2
  have hCheck : SqrtChecked (point 2) := by
    unfold SqrtChecked
    decide +kernel
  exact contains_sqrt hTwo hCheck

private theorem contains_chi : chi.Contains (Real.sqrt 2 - 1) := by
  have hOne : (point 1).Contains (1 : ℝ) := by
    simpa only [Rat.cast_one] using contains_point 1
  simpa only [chi, sub_eq_add_neg] using
    Interval.contains_add contains_sqrtTwo (Interval.contains_neg hOne)

private theorem contains_v : v.Contains (Real.sqrt (Real.sqrt 2 - 1)) := by
  have hCheck : SqrtChecked chi := by
    unfold SqrtChecked
    decide +kernel
  exact contains_sqrt contains_chi hCheck

private theorem valid_scaleBy {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    {I : Interval} {x : ℝ} (hx : I.Contains x) (hf : Valid S T f A) :
    Valid S T (fun s t => (x : ℂ) * f s t) (scaleBy I A) := by
  simpa only [scaleBy, linear, KYNativeZEllipseLinearJet.linear, mul_comm] using
    KYNativeZEllipseLinearJet.valid_linear (mapBox := fun z => z.scaleBy I)
      (c := (x : ℂ)) (fun hz => ComplexBox.contains_scaleBy hz hx) hf

private theorem valid_one (S T : ComplexBox) : Valid S T (fun _ _ => 1) (constant 1) := by
  simpa only [Rat.cast_one] using valid_constant S T 1

private theorem valid_inv_of_nonzero {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (h : nonzero A = true) :
    Valid S T (fun s t => (f s t)⁻¹) (inv S T A) := by
  simp only [nonzero, Bool.and_eq_true, decide_eq_true_eq] at h
  exact valid_inv hf h.1 h.2

private theorem value_ne_zero {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (h : nonzero A = true)
    {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t) : f s t ≠ 0 := by
  simp only [nonzero, Bool.and_eq_true, decide_eq_true_eq] at h
  have hLo : (0 : ℝ) < (A.value.normSq.lo : ℝ) := by exact_mod_cast h.1
  exact Complex.normSq_pos.mp (hLo.trans_le (ComplexBox.contains_normSq (hf.value s t hs ht)).1)

private theorem norm_le_of_cap {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t)
    {r : ℚ} (hr : 0 ≤ r) (h : cap S T A ≤ r ^ 2) :
    ‖f s t‖ ≤ (r : ℝ) :=
  KYNativeZFrontierCaps.norm_le hf hs ht hr h

/-- A column test bounds the radial offset, the paired quartic average, and
the two individual compact coordinates. -/
theorem columnOK_sound {S T : ComplexBox} {L : ColumnLimits} {A B C : Jet}
    {radial k ks : ℂ → ℂ → ℂ}
    (hRadial : Valid S T radial A) (hK : Valid S T k B) (hKs : Valid S T ks C)
    (hRadialLim : 0 ≤ L.radial) (hFirstLim : 0 ≤ L.first) (hPartnerLim : 0 ≤ L.partner)
    (hOK : columnOK S T L A B C = true) {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t) :
    ‖radial s t‖ ≤ (L.radial : ℝ) ∧
      (‖k s t‖ ^ 4 + ‖ks s t‖ ^ 4) / 2 ≤ (L.quartic : ℝ) ∧
      ‖k s t‖ ≤ (L.first : ℝ) ∧ ‖ks s t‖ ≤ (L.partner : ℝ) := by
  simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hOK
  obtain ⟨hr, hk, hks, hq⟩ := hOK
  exact ⟨norm_le_of_cap hRadial hs ht hRadialLim hr,
    KYNativeZFrontierCaps.quartic_le hK hKs hs ht hq,
    norm_le_of_cap hK hs ht hFirstLim hk, norm_le_of_cap hKs hs ht hPartnerLim hks⟩

private theorem valid_factor {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) :
    Valid S T (fun s t => 1 - (Real.sqrt (Real.sqrt 2 - 1) : ℂ) * f s t)
      (sub S T (constant 1) (scaleBy v A)) :=
  valid_sub (valid_one S T) (valid_scaleBy contains_v hf)

private theorem valid_shift {S T : ComplexBox} {f g : ℂ → ℂ → ℂ} {A B : Jet}
    (hf : Valid S T f A) (hg : Valid S T g B) :
    Valid S T (fun s t =>
      (Real.sqrt 2 : ℂ) * (Real.sqrt (Real.sqrt 2 - 1) : ℂ) * (f s t + g s t))
      (scaleBy (S33PsiRoundedComplex.mul sqrtTwo v) (add S T A B)) := by
  simpa only [Complex.ofReal_mul] using
    valid_scaleBy (S33PsiRoundedComplex.contains_mul contains_sqrtTwo contains_v) (valid_add hf hg)

private theorem valid_radialOffset {S T : ComplexBox} {r : ℂ → ℂ → ℂ} {R : Jet}
    (hr : Valid S T r R) :
    Valid S T (fun s t => (Real.sqrt 2 : ℂ) * (1 - r s t ^ 2) - 17 / 20)
      (sub S T (scaleBy sqrtTwo (sub S T (constant 1) (square S T R))) (constant (17 / 20))) := by
  have hSquare : Valid S T (fun s t => r s t ^ 2) (square S T R) := by
    simpa only [pow_two, square] using valid_mul hr hr
  have hOffset : Valid S T (fun _ _ => (17 / 20 : ℂ)) (constant (17 / 20)) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using valid_constant S T (17 / 20)
  exact valid_sub (valid_scaleBy contains_sqrtTwo (valid_sub (valid_one S T) hSquare)) hOffset

private theorem valid_compact {S T : ComplexBox} {f a b : ℂ → ℂ → ℂ} {F A B : Jet}
    (hf : Valid S T f F) (ha : Valid S T a A) (hb : Valid S T b B) :
    Valid S T (fun s t => (f s t - (Real.sqrt (Real.sqrt 2 - 1) : ℂ)) * a s t * b s t)
      (mul S T (mul S T (sub S T F (intervalConstant v)) A) B) :=
  valid_mul (valid_mul (valid_sub hf
    (KYNativeZEllipseLinearJet.valid_intervalConstant S T contains_v)) ha) hb

/-- Read the six caps of one translated axis from the exact Boolean test.
The last three conclusions give pointwise nonvanishing for the guarded reciprocals. -/
theorem axisOK_sound {S T : ComplexBox} {L : AxisLimits} {G GS P M : Jet}
    {g gs plus minus : ℂ → ℂ → ℂ}
    (hg : Valid S T g G) (hgs : Valid S T gs GS)
    (hplus : Valid S T plus P) (hminus : Valid S T minus M)
    (hRadialLim : 0 ≤ L.col.radial) (hFirstLim : 0 ≤ L.col.first)
    (hPartnerLim : 0 ≤ L.col.partner) (hRatioLim : 0 ≤ L.ratio) (hShiftLim : 0 ≤ L.shift)
    (hOK : axisOK S T L G GS P M = true) {s t : ℂ} (hs : S.Contains s) (ht : T.Contains t) :
    let rootTwo : ℂ := (Real.sqrt 2 : ℝ)
    let chiValue : ℂ := (Real.sqrt 2 - 1 : ℝ)
    let vValue : ℂ := (Real.sqrt (Real.sqrt 2 - 1) : ℝ)
    let ag := 1 - vValue * g s t
    let aStar := 1 - vValue * gs s t
    let shift := rootTwo * vValue * (g s t + gs s t)
    let den := plus s t - shift
    let r := chiValue * (minus s t / den)
    let k := (g s t - vValue) * aStar * (rootTwo / den)
    let ks := (gs s t - vValue) * ag * (rootTwo / den)
    ‖rootTwo * (1 - r ^ 2) - 17 / 20‖ ≤ (L.col.radial : ℝ) ∧
      (‖k‖ ^ 4 + ‖ks‖ ^ 4) / 2 ≤ (L.col.quartic : ℝ) ∧
      ‖k‖ ≤ (L.col.first : ℝ) ∧ ‖ks‖ ≤ (L.col.partner : ℝ) ∧
      (‖aStar / ag‖ ≤ (L.ratio : ℝ) ∧ ‖ag / aStar‖ ≤ (L.ratio : ℝ)) ∧
      ‖shift‖ ≤ (L.shift : ℝ) ∧ den ≠ 0 ∧ ag ≠ 0 ∧ aStar ≠ 0 := by
  simp only [axisOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hOK
  obtain ⟨hDen, hAg, hAStar, hCol, hRatio, hPartnerRatio, hShift⟩ := hOK
  have hAgValid := valid_factor hg
  have hAStarValid := valid_factor hgs
  have hShiftValid := valid_shift hg hgs
  have hDenValid := valid_sub hplus hShiftValid
  have hInv := valid_inv_of_nonzero hDenValid hDen
  have hRadial := valid_radialOffset (valid_scaleBy contains_chi (valid_mul hminus hInv))
  have hBase := valid_scaleBy contains_sqrtTwo hInv
  have hK := valid_compact hg hAStarValid hBase
  have hKs := valid_compact hgs hAgValid hBase
  obtain ⟨hr, hq, hk, hks⟩ :=
    columnOK_sound hRadial hK hKs hRadialLim hFirstLim hPartnerLim hCol hs ht
  have hra := norm_le_of_cap
    (valid_mul hAStarValid (valid_inv_of_nonzero hAgValid hAg)) hs ht hRatioLim hRatio
  have hrs := norm_le_of_cap
    (valid_mul hAgValid (valid_inv_of_nonzero hAStarValid hAStar)) hs ht hRatioLim hPartnerRatio
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, norm_le_of_cap hShiftValid hs ht hShiftLim hShift,
    value_ne_zero hDenValid hDen hs ht, value_ne_zero hAgValid hAg hs ht,
    value_ne_zero hAStarValid hAStar hs ht⟩
  · simpa only [div_eq_mul_inv] using hr
  · simpa only [div_eq_mul_inv] using hq
  · simpa only [div_eq_mul_inv] using hk
  · simpa only [div_eq_mul_inv] using hks
  · simpa only [div_eq_mul_inv] using hra
  · simpa only [div_eq_mul_inv] using hrs

end Bolza.KYBall.KYNativeZFrontierAxisSound
