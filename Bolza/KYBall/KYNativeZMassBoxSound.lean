/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassBox

/-! Interpret the rational calculation as an enclosure of the native
mass integrand. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassBoxSound

open Complex Set
open ThinPartFermi (Plane)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open KleinDiskCoframe (diskToKlein)
open KleinOctagonSquare (chi)
open OctagonTrialColumns (trialZ upsilon swapZX)
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt SqrtChecked)
open KYNativeZMassBox
open KYNativeZDiskBox (diskBox)
open KYNativeZGaussSeriesBox (lowerBox upperBox lower_contains upper_contains)
open KYNativeZMassColumnBox (column_contains translated_column_contains)
open KYNativeZDiskBox (lengthBox lengthInput onePlusLength rootInput branchBox diskBox diskDenInput)
open KYNativeZGaussSeriesBox (lowerBox upperBox)
open KYNativeZMassColumnBox (columnBox translatedColumnBox translatedDenominator)
open KYNativeZMassRealGeometry (klein_defect turned_klein)
open KYNativeZMassSum (massIntegrand)
open KYNativeZChart (branch disk length)
open KYInverseSchwarzRows (lowerEuler)

set_option maxHeartbeats 1400000 in
theorem mass_contains {Q T C : Interval} {q t c : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hq01 : q ∈ Icc (0 : ℝ) 1) (ht01 : t ∈ Icc (0 : ℝ) 1)
    (checks : (massInputs Q T C).2) :
    (massInputs Q T C).1.Contains (massIntegrand c (q, t)) := by
  let W := argBox Q T
  let H := lowerBox W
  let Z := diskBox Q T C H (upperBox W)
  let z := disk c q t
  let v := normSq z
  let x := Z.normSq
  let X := div (mul (point 2) Z.re) ((point 1).add x)
  let Y := div (mul (point 2) Z.im) ((point 1).add x)
  let E := div ((point 1).add x.neg) ((point 1).add x)
  let h := div sqrtTwo (point 2)
  let X' := mul (X.add Y) h
  let Y' := mul (Y.add X.neg) h
  let m2 := (point 1).add (square T)
  let normInput := (minusArgBox W).normSq
  let k := diskToKlein z
  let u := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I) * z
  let k' : Plane := ((k.1 + k.2) / Real.sqrt 2, (k.2 - k.1) / Real.sqrt 2)
  let e := (1 - v) / (1 + v)
  obtain ⟨hTwo, hV, hLen, hD, hRoot, hCD, hCDpos, hH, hxlt, hipos,
    hTwoPos, hn₁, hn₂, hm, hw₁, hden⟩ := checks
  have hone : (point 1).Contains (1 : ℝ) := by simpa using S33PsiRoundedComplex.contains_point 1
  have htwo : (point 2).Contains (2 : ℝ) := by simpa using S33PsiRoundedComplex.contains_point 2
  have hb := KYNativeZDiskBox.branch_contains hq ht hLen hD
  have hw : W.Contains (branch q t ^ 4) := by
    simpa only [argBox, W, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      ComplexBox.contains_square (ComplexBox.contains_square hb)
  have hRad := KYNativeZGaussGeometry.argument_norm_le hq01 ht01
  have hl := lower_contains hw hRad
  have hu := upper_contains hw hRad
  have hz : Z.Contains z := KYNativeZDiskBox.disk_contains hq ht hc hl hu hLen hRoot hCD hCDpos hH
  have hx : x.Contains v := ComplexBox.contains_normSq hz
  have hv : v < 1 := hx.2.trans_lt (by exact_mod_cast hxlt)
  have hnorm : ‖z‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [v, normSq_eq_norm_sq, one_pow] using hv
  have hi := Interval.contains_add hone hx
  have hX : X.Contains k.1 := S33PsiRoundedComplex.contains_div
    (S33PsiRoundedComplex.contains_mul htwo hz.1) hi hipos
  have hY : Y.Contains k.2 := S33PsiRoundedComplex.contains_div
    (S33PsiRoundedComplex.contains_mul htwo hz.2) hi hipos
  have hE : E.Contains e := by
    simpa only [e, sub_eq_add_neg] using S33PsiRoundedComplex.contains_div
      (Interval.contains_add hone (Interval.contains_neg hx)) hi hipos
  have he : 0 < e := div_pos (sub_pos.mpr hv)
    (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z))
  have hk : d k = e ^ 2 := klein_defect z
  have hk' : d k' = e ^ 2 := by
    have hturn := turned_klein z
    change ‖u‖ = ‖z‖ ∧ diskToKlein u = k' at hturn
    rw [← hturn.2, klein_defect, normSq_eq_norm_sq, hturn.1, ← normSq_eq_norm_sq]
  have hSqrt := S33PsiRoundedComplex.contains_sqrt htwo hTwo
  have hChi : chiBox.Contains chi := by
    simpa only [sqrtTwo, chiBox, chi, sub_eq_add_neg] using
      Interval.contains_add hSqrt (Interval.contains_neg hone)
  have hUps : upsilonBox.Contains upsilon := by
    have heq : 1 - chi ^ 2 = 2 * chi := by
      unfold chi
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [upsilon, heq, upsilonBox, upsilonInput] using S33PsiRoundedComplex.contains_sqrt
      (S33PsiRoundedComplex.contains_mul htwo hChi) hV
  have hHalf : h.Contains (1 / Real.sqrt 2) := by
    have heq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      apply (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne').mpr
      simpa only [← pow_two, mul_one, one_mul] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← heq]
    exact S33PsiRoundedComplex.contains_div hSqrt htwo hTwoPos
  have hX' : X'.Contains k'.1 := by
    simpa only [k', ← div_eq_mul_one_div] using
      S33PsiRoundedComplex.contains_mul (Interval.contains_add hX hY) hHalf
  have hY' : Y'.Contains k'.2 := by
    simpa only [k', sub_eq_add_neg, ← div_eq_mul_one_div] using
      S33PsiRoundedComplex.contains_mul (Interval.contains_add hY (Interval.contains_neg hX)) hHalf
  have hS := Interval.contains_add (Interval.contains_add
    (column_contains hSqrt hX hY hE he.le hk)
    (translated_column_contains hSqrt hChi hUps hX hY hE he.le
      (by rw [hk]; exact sq_pos_of_pos he) hk hn₁))
    (translated_column_contains hSqrt hChi hUps hX' hY' hE he.le
      (by rw [hk']; exact sq_pos_of_pos he) hk' hn₂)
  have hmBox := S33PsiRoundedComplex.contains_sqrt
    (Interval.contains_add hone (S33PsiRoundedComplex.contains_square ht)) hm
  have hLenBox := KYNativeZDiskBox.length_contains hq ht hLen
  have hMinus : (minusArgBox W).Contains (1 - branch q t ^ 4) := by
    refine ⟨?_, ?_⟩
    · simpa only [minusArgBox, sub_re, one_re, sub_eq_add_neg, add_re, neg_re] using
        Interval.contains_add hone (Interval.contains_neg hw.1)
    · simpa only [minusArgBox, sub_im, one_im, zero_sub] using Interval.contains_neg hw.2
  have hNorm : (sqrt normInput).Contains ‖1 - branch q t ^ 4‖ := by
    have h := S33PsiRoundedComplex.contains_sqrt (ComplexBox.contains_normSq hMinus) hw₁
    simpa only [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h
  have hx' := S33PsiRoundedComplex.contains_square (Interval.contains_add hone (Interval.contains_neg hx))
  have hDen := S33PsiRoundedComplex.contains_mul
    (S33PsiRoundedComplex.contains_mul
      (S33PsiRoundedComplex.contains_mul hmBox hLenBox) (Interval.contains_add hone hLenBox))
    (S33PsiRoundedComplex.contains_mul
      (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_mul hc hNorm)
        (S33PsiRoundedComplex.contains_square (ComplexBox.contains_normSq hl))) hx')
  have hNum := S33PsiRoundedComplex.contains_mul
    (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_point 64) hq) hS
  have hResult := S33PsiRoundedComplex.contains_div hNum hDen hden
  have heq : massIntegrand c (q, t) =
      (64 * q * (trialZ k ^ 2 + trialZ (swapZX k) ^ 2 + trialZ (swapZX k') ^ 2)) /
        ((Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t)) *
          (c * ‖1 - branch q t ^ 4‖ * normSq (lowerEuler (branch q t ^ 4)) ^ 2 * (1 - v) ^ 2)) := by
    rw [KYNativeZMassColumns.mass_eq_columns c (q, t) hnorm]
    dsimp only
    unfold KYNativeZArea.density
    have hNormPow (w : ℂ) : ‖w‖ ^ 4 = normSq w ^ 2 := by
      rw [normSq_eq_norm_sq, ← pow_mul]
    rw [hNormPow, ← normSq_eq_norm_sq]
    change 32 * (2 * q / _) * _ = _
    dsimp only [k, k', v, z]
    ring
  rw [heq]
  simpa only [massInputs, sqrtTwo, onePlusLength, Rat.cast_ofNat, sub_eq_add_neg,
    W, H, Z, x, X, Y, E, h, X', Y', m2, normInput] using hResult

private theorem q_unit : ∀ i : Fin 23, 0 ≤ (qBox i).lo ∧ (qBox i).hi ≤ 1 := by
  decide +kernel

private theorem t_unit : ∀ j : Fin 11, 0 ≤ (tBox j).lo ∧ (tBox j).hi ≤ 1 := by
  decide +kernel

theorem sample_of_check {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ))
    (i : Fin 23) (j : Fin 11) (hCheck : SampleChecked i j)
    {p : Plane} (hp : p ∈ KYNativeZMassSum.nodeBox i j) :
    massIntegrand c p ∈ Icc (KYNativeZMassExport.sampleLo i j : ℝ)
      (KYNativeZMassExport.sampleHi i j : ℝ) := by
  have hq : (qBox i).Contains p.1 := S33PsiDyadicRounding.contains_roundOut hp.1
  have ht : (tBox j).Contains p.2 := S33PsiDyadicRounding.contains_roundOut hp.2
  have hs : scaleBox.Contains c := by
    apply S33PsiDyadicRounding.contains_roundOut
    simpa only [Interval.Contains, Set.mem_Icc, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      using hc
  have hq01 : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨(by exact_mod_cast (q_unit i).1 : (0 : ℝ) ≤ ((qBox i).lo : ℝ)).trans hq.1,
      hq.2.trans (by exact_mod_cast (q_unit i).2)⟩
  have ht01 : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨(by exact_mod_cast (t_unit j).1 : (0 : ℝ) ≤ ((tBox j).lo : ℝ)).trans ht.1,
      ht.2.trans (by exact_mod_cast (t_unit j).2)⟩
  have h := mass_contains hq ht hs hq01 ht01 hCheck.1
  have hLo : (KYNativeZMassExport.sampleLo i j : ℝ) ≤
      ((massInputs (qBox i) (tBox j) scaleBox).1.lo : ℝ) := by
    exact_mod_cast hCheck.2.1
  have hHi : ((massInputs (qBox i) (tBox j) scaleBox).1.hi : ℝ) ≤
      (KYNativeZMassExport.sampleHi i j : ℝ) := by
    exact_mod_cast hCheck.2.2
  exact ⟨hLo.trans h.1, h.2.trans hHi⟩

theorem values_of_checks {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ))
    (h : ∀ i j, SampleChecked i j) :
    KYNativeZMassSum.ValuesEnclosed c KYNativeZMassExport.sampleLo KYNativeZMassExport.sampleHi :=
  fun i j _ hp => sample_of_check hc i j (h i j) hp

end Bolza.KYBall.KYNativeZMassBoxSound

#print axioms Bolza.KYBall.KYNativeZMassBoxSound.mass_contains
#print axioms Bolza.KYBall.KYNativeZMassBoxSound.sample_of_check
#print axioms Bolza.KYBall.KYNativeZMassBoxSound.values_of_checks
