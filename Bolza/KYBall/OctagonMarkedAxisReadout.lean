/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisRealValues
import Bolza.PaperSkeleton.BolzaFN.C7Theta.FourthRootArc

/-! The marked affine coordinate increases on the upward arithmetic axis.
The normalized fourth-power readout comes from the C7 axis proof. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonMarkedAxisReadout

open Set Topology Complex GluedCurve
open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (pOct)
open R2EOctagonBelyiSide.Points (midpoint)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient betaOct)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe)
open R2FMetricTransport.Base (BiholomorphicComparison)
open WPNativeBolzaEvaluation (Geometry systole systole_pos)
open PaperSkeleton.BolzaFN.C7Theta
open AxisGeometry (axisLine)
open R2CCyclicCoverIdentification (betaC)
open OctagonMarkedDeveloping (comparisonIsometry projection_comparisonIsometry)

local notation "b" => systole / 2
local notation "branch" => BranchProjection.branch

/-- The same marked development used for the chamber takes the closed axis
interval onto the positive real affine branch arc, in increasing order. -/
theorem exists_axis_readout (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hm : branch (F.homeomorph (pOct midpoint)) = ((1 : ℂ) : OnePoint ℂ)) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 b) ∧ StrictMonoOn r (Icc 0 b) ∧
      r 0 = 0 ∧ r b = 1 ∧ ∀ t ∈ Icc 0 b,
        branch (G.projection (comparisonIsometry G F (axisLine t))) = ((r t : ℂ) : OnePoint ℂ) := by
  obtain ⟨f, hfc, hf0, hf1, hf, hfi, hβ⟩ := AxisRealValues.betaOct_axis_interval N
  let q (t : ℝ) := branch (F.homeomorph (pOct (axisLine t)))
  let w (t : ℝ) := finiteChart (q t)
  have hb : 0 < b := div_pos systole_pos (by norm_num)
  have h₀ : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have h₁ : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  have hcomp (t : ℝ) (ht : t ∈ Icc 0 b) :
      OnePoint.map (fun z : ℂ => z ^ 4) (q t) = ((f t : ℂ) : OnePoint ℂ) := by
    have he := congrFun F.beta_comp (pOct (axisLine t))
    exact he.trans (hβ t ht)
  have hq (t : ℝ) (ht : t ∈ Icc 0 b) : q t = (w t : OnePoint ℂ) := by
    have hfin : q t ≠ OnePoint.infty := by
      intro hi
      have he := hcomp t ht
      rw [hi, OnePoint.map_infty] at he
      exact OnePoint.infty_ne_coe _ he
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfin
    exact hz.symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ)
      (show z = w t by unfold w; rw [← hz, finiteChart_coe]))
  have hw4 (t : ℝ) (ht : t ∈ Icc 0 b) : w t ^ 4 = (f t : ℂ) := by
    have he := hcomp t ht
    rw [hq t ht, OnePoint.map_some] at he
    exact OnePoint.coe_injective he
  have hw0 : w 0 = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 4)
    simpa only [hf0, Complex.ofReal_zero] using hw4 0 h₀
  have hw1 : w b = 1 := by
    have he : q b = ((1 : ℂ) : OnePoint ℂ) := by simpa only [q, AxisGeometry.axis_half] using hm
    simp only [w, he, finiteChart_coe]
  have hqc : Continuous q := BranchProjection.branch_continuous.comp (F.homeomorph.continuous.comp
    ((ThinPartEmbeddedCollar.ambientProjection_continuous
      R2EOctagonBelyiSide.Action.octagonGroup).comp AxisGeometry.axis_isometry.continuous))
  have hwc : ContinuousOn w (Icc 0 b) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr
      (hqc.continuousOn.congr (fun t ht => (hq t ht).symm))
  let W (t : ℝ) := -(w t) * I
  have hW (t : ℝ) (ht : t ∈ Icc 0 b) : W t ^ 4 = (f t : ℂ) := by
    have hI : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    change (-(w t) * I) ^ 4 = (f t : ℂ)
    rw [mul_pow, hI, mul_one, neg_pow, hw4 t ht]
    norm_num
  have hfpos (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 < f t := by
    have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
    exact lt_of_le_of_ne (hf ht').1 (fun he => ht.1.ne' (hfi ht' h₀ (he.symm.trans hf0.symm)))
  have himage := FourthRootArc.image_eq_segment hb (hwc.neg.mul continuousOn_const)
    (show W 0 = 0 by simp [W, hw0]) (show W b = -I by simp [W, hw1]) hf hfpos hW
  have hreal (t : ℝ) (ht : t ∈ Icc 0 b) : w t = ((w t).re : ℂ) := by
    have hmem := mem_image_of_mem W ht
    change W '' Icc 0 b = (fun x : ℝ => -(x : ℂ) * I) '' Icc 0 1 at himage
    rw [himage] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    have he : w t = (x : ℂ) :=
      neg_injective (mul_right_cancel₀ I_ne_zero hx.symm)
    rw [he, Complex.ofReal_re]
  have hinj : InjOn (fun t => (w t).re) (Icc 0 b) := by
    intro s hs t ht he
    apply hfi hs ht
    change (w s).re = (w t).re at he
    apply Complex.ofReal_injective
    rw [← hw4 s hs, ← hw4 t ht, hreal s hs, hreal t ht, he]
  refine ⟨fun t => (w t).re, Complex.continuous_re.comp_continuousOn hwc, ?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.strictMonoOn_of_injOn_Icc hb.le
    · simp [hw0, hw1]
    · exact Complex.continuous_re.comp_continuousOn hwc
    · exact hinj
  · simp [hw0]
  · simp [hw1]
  · intro t ht
    rw [projection_comparisonIsometry]
    exact (hq t ht).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (hreal t ht))

end Bolza.KYBall.OctagonMarkedAxisReadout

#print axioms Bolza.KYBall.OctagonMarkedAxisReadout.exists_axis_readout
