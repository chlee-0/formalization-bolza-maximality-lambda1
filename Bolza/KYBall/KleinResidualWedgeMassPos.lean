/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualSideLoad

/-! The literal trial has positive mass on the side-normal wedge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualWedgeMassPos

open MeasureTheory Set
open ThinPartFermi (Plane)
open KleinResidualSideMass (sidePolynomial)
open KleinResidualSideLoad (sideLoad sideLoad_continuous)
open KleinResidualWedgeMoments (wedge integrableOn_wedge)
open OctagonResidualTrial (coefficients polynomial radiusSq omega sideFactor)

private theorem sidePolynomial_continuous : Continuous sidePolynomial := by
  have he (p : Plane) : sidePolynomial p = sideLoad 0 p - sideLoad 1 p := by
    unfold sideLoad
    ring
  rw [funext he]
  exact (sideLoad_continuous 0).sub (sideLoad_continuous 1)

private theorem polynomial_axis_pos : 0 < polynomial (3 / 5) 0 := by
  unfold polynomial
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · norm_num [sideFactor, coefficients]
    · intro i _ hi
      rw [sub_self, zero_pow hi, mul_zero, zero_mul]
    · simp
  · intro j _ hj
    rw [zero_pow hj]
    exact Finset.sum_eq_zero fun i _ => mul_zero _
  · simp

theorem wedge_mass_pos {k : ℝ} (hk : 0 < k) :
    0 < ∫ p in wedge k, sidePolynomial p ^ 2 := by
  let r := Real.sqrt (3 / 5 : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr₁ : r < 1 := (sq_lt_sq₀ hr.le zero_le_one).mp (by
    dsimp only [r]; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hAxis : 0 < sidePolynomial (r, 0) := by
    unfold sidePolynomial radiusSq omega
    simp only [Prod.fst, Prod.snd, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, add_zero]
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (3 / 5 : ℝ))]
    exact polynomial_axis_pos
  have hC := sidePolynomial_continuous
  have hLine : Continuous (fun v : ℝ => sidePolynomial (r,v)) :=
    hC.comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {v : ℝ | 0 < sidePolynomial (r,v)} := isOpen_lt continuous_const hLine
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hAxis)
  let v := min (ε / 2) (k * r / 2)
  have hv : 0 < v := lt_min (by linarith) (half_pos (mul_pos hk hr))
  have hvε : v < ε := (min_le_left _ _).trans_lt (by linarith)
  have hvk : v < k * r := (min_le_right _ _).trans_lt (by linarith [mul_pos hk hr])
  have hIn : v ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hv]
    exact hvε
  have hpos : 0 < sidePolynomial (r,v) := hBall hIn
  have hW : IsOpen (wedge k) := by
    have hX : Continuous (fun p : Plane => p.1) := continuous_fst
    have hY : Continuous (fun p : Plane => p.2) := continuous_snd
    have hK : Continuous (fun p : Plane => k * p.1) := continuous_const.mul hX
    change IsOpen ({p : Plane | (0 : ℝ) < p.2} ∩
      ({p : Plane | p.2 < k * p.1} ∩ {p : Plane | p.1 < (1 : ℝ)}))
    have h0 : Continuous (fun _ : Plane => (0 : ℝ)) := continuous_const
    have h1 : Continuous (fun _ : Plane => (1 : ℝ)) := continuous_const
    exact (isOpen_lt h0 hY).inter ((isOpen_lt hY hK).inter (isOpen_lt hX h1))
  have hU : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
  have hN : IsOpen (Function.support fun p : Plane => sidePolynomial p ^ 2) :=
    hU.preimage (hC.pow 2)
  have hn : 0 ≤ᵐ[volume.restrict (wedge k)] fun p : Plane => sidePolynomial p ^ 2 :=
    ae_of_all _ fun p => sq_nonneg _
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (integrableOn_wedge hk (hC.pow 2))]
  exact (hN.inter hW).measure_pos volume ⟨(r,v), pow_ne_zero _ hpos.ne', hv, hvk, hr₁⟩

end Bolza.KYBall.KleinResidualWedgeMassPos

#print axioms Bolza.KYBall.KleinResidualWedgeMassPos.wedge_mass_pos
