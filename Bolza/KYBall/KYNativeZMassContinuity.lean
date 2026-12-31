/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassSum
import Bolza.KYBall.KYNativeZMassRealGeometry
import Bolza.KYBall.KYNativeZDensityContinuity

/-! Closed-square continuity for the exact mass integrand. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassContinuity

open Complex Set
open ThinPartFermi (Plane)
open OctagonTrialColumns (trialZ trialZ_eq_polynomial)
open OctagonResidualTrial (polynomial sideFactor)
open KleinDiskCoframe (diskToKlein)
open KYNativeZMassSum (massIntegrand)
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum

private theorem continuous_sum {ι : Type} (s : Finset ι) (f : ι → Plane → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Plane => (0 : ℝ)))
  | @insert i s hi ih =>
      have h := (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      refine h.congr (fun p => ?_)
      rw [Finset.sum_insert hi] <;> rfl

private theorem trial_continuous : Continuous trialZ := by
  let rad : Plane → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
  let s : Plane → ℝ := fun p => Real.sqrt 2 * rad p
  let w : Plane → ℝ := fun p => (p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4
  have hs : Continuous s := by unfold s rad; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hd : Continuous (fun p : Plane => 1 - rad p) := by unfold rad; fun_prop
  have hSide : Continuous (fun p : Plane => sideFactor (s p) (w p) / 4000000000) := by
    unfold sideFactor
    exact ((continuous_const.sub hs).mul ((continuous_const.sub hs).pow 2) |>.add hw).div_const _
  have hPoly : Continuous (fun p : Plane => polynomial (s p) (w p)) := by
    unfold polynomial
    apply hSide.mul
    apply continuous_sum
    intro j _
    apply continuous_sum
    intro i _
    exact (continuous_const.mul ((hs.sub continuous_const).pow i)).mul (hw.pow j)
  have hRpow := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).comp hd
  have hMul := hRpow.mul hPoly
  exact hMul.congr (fun p => (trialZ_eq_polynomial p).symm)

private theorem klein_continuous : Continuous diskToKlein := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hn : 0 < 1 + normSq z := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  have hd : ContinuousAt (fun w : ℂ => 1 + normSq w) z := by
    simp only [normSq_eq_norm_sq]
    fun_prop
  have hx : ContinuousAt (fun w : ℂ => 2 * w.re) z := by fun_prop
  have hy : ContinuousAt (fun w : ℂ => 2 * w.im) z := by fun_prop
  exact (hx.div hd hn.ne').prodMk (hy.div hd hn.ne')

private theorem fraction_continuousAt (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ContinuousAt (fun w : ℂ => (w - a) / (1 - a * w)) z := by
  have hDen : 1 - a * z ≠ 0 := by
    intro he
    have hNorm : ‖a * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) ha.le).trans_lt hz
    rw [(sub_eq_zero.mp he).symm, norm_one] at hNorm
    exact (lt_irrefl 1) hNorm
  have hNum : ContinuousAt (fun w : ℂ => w - a) z := continuousAt_id.sub continuousAt_const
  have hDenCont : ContinuousAt (fun w : ℂ => 1 - a * w) z :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  exact hNum.div hDenCont hDen

private theorem translate_continuousAt {z : ℂ} (hz : ‖z‖ < 1) : ContinuousAt translate z := by
  let v : ℝ := Real.sqrt (Real.sqrt 2 - 1)
  have hTwoHi : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hv : v < 1 := (Real.sqrt_lt (by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith) (by norm_num)).mpr (by linarith only [hTwoHi])
  have h : ‖(v : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hv
  exact fraction_continuousAt (v : ℂ) z h hz

set_option maxHeartbeats 1000000 in
theorem continuousOn_mass {c : ℝ} (hc : 3 ≤ c) :
    ContinuousOn (massIntegrand c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  let forward : Plane → ℂ := fun x => KYNativeZChart.disk c x.1 x.2
  let z := forward p
  have hDisk : ContinuousAt forward p := KYNativeZDensityContinuity.disk_continuousAt hc hp
  have hz : ‖z‖ < 1 := (KYNativeZDiskUniform.disk_norm_le hc hp.1 hp.2).trans_lt (by norm_num)
  have hturnNorm : ‖turn z‖ = ‖z‖ := (KYNativeZMassRealGeometry.turned_klein z).1
  have hTrial : Continuous diskTrial := trial_continuous.comp klein_continuous
  have hTurn : Continuous turn := by unfold turn; fun_prop
  have hTranslate : ContinuousAt (translate ∘ forward) p :=
    ContinuousAt.comp (g := translate) (f := forward) (x := p) (translate_continuousAt hz) hDisk
  have hTurned : ContinuousAt (turn ∘ forward) p := hTurn.continuousAt.comp hDisk
  have hTranslateTurned : ContinuousAt (translate ∘ (turn ∘ forward)) p :=
    ContinuousAt.comp (g := translate) (f := turn ∘ forward) (x := p)
      (translate_continuousAt (hturnNorm.trans_lt hz)) hTurned
  have hX := (hTrial.continuousAt.comp hTranslate).pow 2
  have hY := (hTrial.continuousAt.comp hTranslateTurned).pow 2
  have hZ := (hTrial.continuousAt.comp hDisk).pow 2
  have hCols := ((hX.add hY).add hZ).continuousWithinAt (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hDen := KYNativeZDensityContinuity.density_continuousOn hc p hp
  unfold massIntegrand
  exact (((continuousWithinAt_const.mul hDen).mul hCols).div_const (3 : ℝ))

end Bolza.KYBall.KYNativeZMassContinuity

#print axioms Bolza.KYBall.KYNativeZMassContinuity.continuousOn_mass
