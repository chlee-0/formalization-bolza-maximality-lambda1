/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartWeightedDivergence

/-! Cancellation of the inner flux in a product chart across one trial wall. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialWallFlux

open MeasureTheory Set
open scoped ContDiff
open ThinPartWeightedDivergence (Plane divergence directional linear_components)

private theorem divergence_integrableOn_box (V : Plane → Plane) {p q : Plane}
    (hV : ∀ x ∈ Icc p q, ContDiffAt ℝ 1 V x) :
    IntegrableOn (divergence V) (Icc p q) := by
  have hc : ContinuousOn (divergence V) (Icc p q) := by
    intro x hx
    have hx₁ := ((hV x hx).fst.fderiv_right (m := 0) (by simp)).continuousAt
    have hx₂ := ((hV x hx).snd.fderiv_right (m := 0) (by simp)).continuousAt
    exact ((hx₁.clm_apply continuousAt_const).add
      (hx₂.clm_apply continuousAt_const)).continuousWithinAt
  exact hc.integrableOn_compact isCompact_Icc

/-- The sum of the two coordinate divergence integrals vanishes when the
outer flux is zero and the first components agree along the vertical wall.
Each field only needs its own C¹ extension up to the wall. -/
theorem integral_divergence_across_wall {a m b c d : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d) (U V : Plane → Plane)
    (hU : ∀ p ∈ Icc ((a, c) : Plane) (m, d), ContDiffAt ℝ 1 U p)
    (hV : ∀ p ∈ Icc ((m, c) : Plane) (b, d), ContDiffAt ℝ 1 V p)
    (hLeft : ∀ y, (U (a, y)).1 = 0) (hRight : ∀ y, (V (b, y)).1 = 0)
    (hBottomU : ∀ x, (U (x, c)).2 = 0) (hTopU : ∀ x, (U (x, d)).2 = 0)
    (hBottomV : ∀ x, (V (x, c)).2 = 0) (hTopV : ∀ x, (V (x, d)).2 = 0)
    (hWall : ∀ y ∈ Icc c d, (U (m, y)).1 = (V (m, y)).1) :
    (∫ p in Icc ((a, c) : Plane) (m, d), divergence U p) +
      (∫ p in Icc ((m, c) : Plane) (b, d), divergence V p) = 0 := by
  have hUL := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p => (U p).1) (fun p => (U p).2)
    (fderiv ℝ (fun p => (U p).1)) (fderiv ℝ (fun p => (U p).2))
    (a, c) (m, d) (show ((a, c) : Plane) ≤ (m, d) from ⟨ham, hcd⟩)
    (fun p hp => (hU p hp).fst.continuousAt.continuousWithinAt)
    (fun p hp => (hU p hp).snd.continuousAt.continuousWithinAt)
    (fun p hp => ((hU p ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩).fst.differentiableAt
      one_ne_zero).hasFDerivAt)
    (fun p hp => ((hU p ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩).snd.differentiableAt
      one_ne_zero).hasFDerivAt)
    (divergence_integrableOn_box U hU)
  have hVR := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p => (V p).1) (fun p => (V p).2)
    (fderiv ℝ (fun p => (V p).1)) (fderiv ℝ (fun p => (V p).2))
    (m, c) (b, d) (show ((m, c) : Plane) ≤ (b, d) from ⟨hmb, hcd⟩)
    (fun p hp => (hV p hp).fst.continuousAt.continuousWithinAt)
    (fun p hp => (hV p hp).snd.continuousAt.continuousWithinAt)
    (fun p hp => ((hV p ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩).fst.differentiableAt
      one_ne_zero).hasFDerivAt)
    (fun p hp => ((hV p ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩).snd.differentiableAt
      one_ne_zero).hasFDerivAt)
    (divergence_integrableOn_box V hV)
  have hs : (∫ y in c..d, (U (m, y)).1) = ∫ y in c..d, (V (m, y)).1 := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact hWall y (by simpa only [uIcc_of_le hcd] using hy)
  simp only [hLeft, hBottomU, hTopU, intervalIntegral.integral_zero,
    sub_zero, zero_add] at hUL
  simp only [hRight, hBottomV, hTopV, intervalIntegral.integral_zero,
    zero_sub, sub_zero, add_zero] at hVR
  unfold divergence
  linarith only [hUL, hVR, hs]

theorem divergence_test_smul {η : Plane → ℝ} {W : Plane → Plane} {p : Plane}
    (hη : ContDiffAt ℝ 1 η p) (hW : ContDiffAt ℝ 1 W p) :
    divergence (fun x => η x • W x) p = η p * divergence W p + directional η W p := by
  have hη' := hη.differentiableAt one_ne_zero
  have hW₁ := hW.fst.differentiableAt one_ne_zero
  have hW₂ := hW.snd.differentiableAt one_ne_zero
  change fderiv ℝ (fun x => η x * (W x).1) p (1, 0) +
    fderiv ℝ (fun x => η x * (W x).2) p (0, 1) = _
  rw [fderiv_fun_mul hη' hW₁, fderiv_fun_mul hη' hW₂, directional,
    linear_components (fderiv ℝ η p) (W p)]
  simp only [divergence, IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul]
  ring

/-- Integration by parts across a vertical trial wall for a test with
zero exterior trace. Taking the fields to be the two planar gradients
gives the weak Laplacian identity on these two rectangles. -/
theorem integral_by_parts_across_wall {a m b c d : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d) (U V : Plane → Plane) (η : Plane → ℝ)
    (hη : ContDiff ℝ 1 η)
    (hU : ∀ p ∈ Icc ((a, c) : Plane) (m, d), ContDiffAt ℝ 1 U p)
    (hV : ∀ p ∈ Icc ((m, c) : Plane) (b, d), ContDiffAt ℝ 1 V p)
    (hLeft : ∀ y, η (a, y) = 0) (hRight : ∀ y, η (b, y) = 0)
    (hBottom : ∀ x, η (x, c) = 0) (hTop : ∀ x, η (x, d) = 0)
    (hWall : ∀ y ∈ Icc c d, (U (m, y)).1 = (V (m, y)).1) :
    (∫ p in Icc ((a, c) : Plane) (m, d), η p * divergence U p + directional η U p) +
      (∫ p in Icc ((m, c) : Plane) (b, d), η p * divergence V p + directional η V p) = 0 := by
  have hf := integral_divergence_across_wall ham hmb hcd
    (fun p => η p • U p) (fun p => η p • V p)
    (fun p hp => hη.contDiffAt.smul (hU p hp)) (fun p hp => hη.contDiffAt.smul (hV p hp))
    (fun y => by simp [hLeft y]) (fun y => by simp [hRight y])
    (fun x => by simp [hBottom x]) (fun x => by simp [hTop x])
    (fun x => by simp [hBottom x]) (fun x => by simp [hTop x])
    (fun y hy => congrArg (η (m, y) * ·) (hWall y hy))
  calc
    _ = (∫ p in Icc ((a, c) : Plane) (m, d), divergence (fun x => η x • U x) p) +
        (∫ p in Icc ((m, c) : Plane) (b, d), divergence (fun x => η x • V x) p) := by
      congr 1
      · exact setIntegral_congr_fun measurableSet_Icc fun p hp =>
          (divergence_test_smul hη.contDiffAt (hU p hp)).symm
      · exact setIntegral_congr_fun measurableSet_Icc fun p hp =>
          (divergence_test_smul hη.contDiffAt (hV p hp)).symm
    _ = 0 := hf

end Bolza.KYBall.TrialWallFlux

#print axioms Bolza.KYBall.TrialWallFlux.integral_divergence_across_wall
#print axioms Bolza.KYBall.TrialWallFlux.integral_by_parts_across_wall
