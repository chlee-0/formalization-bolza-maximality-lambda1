/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberSchwarzConstants
public import Bolza.NativeChamberSchwarzPfaff
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual edge Euler rows after the substitution towards the vertex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzVertexRows

open Complex Filter Set
open scoped Topology
open NativeChamberSchwarzGerms (Chart)
open NativeChamberSchwarzPfaff (euler_pfaff)
open ThinPartVertexEulerIntegral (euler weightedTerm weightedTerm_norm_integral
  euler_eq_series_of_summable_norm euler_analytic_halfplane)
open ThinPartVertexBetaMoments (beta beta_pos)

private theorem euler_eq_series_bounded (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hac : a < c) (hbc : b < c) (hb₁ : b ≤ 1) (w : ℂ) (hw : ‖w‖ < 1) :
    euler a b c w = ∑' n, ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) * w^n := by
  have hcb := sub_pos.mpr hbc
  have hBeta := (beta_pos b (c-b) hb hcb).le
  have hGeom : Summable (fun n : ℕ => ‖w‖^n) :=
    summable_geometric_of_abs_lt_one (by simpa only [abs_norm] using hw)
  apply euler_eq_series_of_summable_norm a b c hb hcb w hw
  apply Summable.of_nonneg_of_le _ _ (hGeom.mul_left (beta b (c-b)))
  · intro n
    rw [weightedTerm_norm_integral a b c ha hb hcb w n]
    have hc := ThinPartVertexDenominator.coefficient_bounds a b c ha hb
      (ha.trans hac) hac.le hb₁ n
    exact mul_nonneg (mul_nonneg hBeta hc.1) (pow_nonneg (norm_nonneg w) n)
  · intro n
    rw [weightedTerm_norm_integral a b c ha hb hcb w n]
    have hc := ThinPartVertexDenominator.coefficient_bounds a b c ha hb
      (ha.trans hac) hac.le hb₁ n
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hBeta hc.2) (pow_nonneg (norm_nonneg w) n)

/-- The actual Euler integrals are symmetric in the two top parameters.
The local series comparison only uses a geometric bound in the open disk. -/
theorem euler_swap (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hac : a < c)
    (hbc : b < c) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (w : ℂ) (hw : w.re < 1) :
    euler a b c w = euler b a c w := by
  let U : Set ℂ := {z | z.re < 1}
  have hConn : IsPreconnected U :=
    ((convex_Iio (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have h₀ : (0 : ℂ) ∈ U := by simp [U]
  have hEq : euler a b c =ᶠ[𝓝 (0 : ℂ)] euler b a c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 from zero_lt_one)]
      with z hz
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [euler_eq_series_bounded a b c ha hb hac hbc hb₁ z hz',
      euler_eq_series_bounded b a c hb ha hbc hac ha₁ z hz']
    apply tsum_congr
    intro n
    have hCoeff : ordinaryHypergeometricCoefficient a b c n =
        ordinaryHypergeometricCoefficient b a c n := by
      unfold ordinaryHypergeometricCoefficient
      ring
    rw [hCoeff]
  exact (euler_analytic_halfplane a b c ha.le hb (sub_pos.mpr hbc)).eqOn_of_preconnected_of_eventuallyEq
    (euler_analytic_halfplane b a c hb.le ha (sub_pos.mpr hac)) hConn h₀ hEq hw

/-- Both Euler rows of the actual edge chart after Pfaff substitution. -/
theorem edge_euler_pfaff (x : ℂ) (hx : x.re < 1) :
    Chart.edge.lowerEuler x = (1-x)^(-(1/48 : ℂ)) *
      euler (1/48) (17/48) (1/2) (x/(x-1)) ∧
    Chart.edge.upperEuler x = (1-x)^(-(25/48 : ℂ)) *
      euler (25/48) (41/48) (3/2) (x/(x-1)) := by
  have he := Chart.parameters.2.2
  have ha : Chart.edge.a = 7/48 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.1) he
  have hb : Chart.edge.b = 1/48 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1) he
  have hc : Chart.edge.c = 1/2 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.1) he
  have hA : Chart.edge.upperA = 25/48 :=
    congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.1) he
  have hB : Chart.edge.upperB = 31/48 :=
    congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2.1) he
  have hC : Chart.edge.upperC = 3/2 :=
    congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => p.2.2.2.2.2) he
  constructor
  · rw [Chart.lowerEuler, ha, hb, hc,
      euler_swap (7/48) (1/48) (1/2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx]
    simpa only [ofReal_div, ofReal_ofNat, ofReal_one, show (1/2 : ℝ) - 7/48 = 17/48 by norm_num]
      using euler_pfaff (1/48) (7/48) (1/2) x (by norm_num) (by norm_num) hx
  · rw [Chart.upperEuler, hA, hB, hC]
    simpa only [ofReal_div, ofReal_ofNat, show (3/2 : ℝ) - 31/48 = 41/48 by norm_num]
      using euler_pfaff (25/48) (31/48) (3/2) x (by norm_num) (by norm_num) hx

/-- The ratio of the original and transformed Frobenius powers. -/
def edgePhase (x : ℂ) : ℂ :=
  x^(1/2 : ℂ) / ((1-x)^(1/2 : ℂ) * (x/(x-1))^(1/2 : ℂ))

/-- The Frobenius power acquires a square root of minus one
under Pfaff's substitution on the edge side of the vertex overlap. -/
theorem edge_phase_sq (x : ℂ) (hx : x.re < 0) : edgePhase x ^ 2 = -1 := by
  unfold edgePhase
  have hroot (y : ℂ) : (y^(1/2 : ℂ))^2 = y := by
    simpa only [one_div, Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow y (show (2 : ℕ) ≠ 0 by decide)
  have hx₀ : x ≠ 0 := by intro h; simpa [h] using hx
  have h₁ : (1-x : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [one_re] at he
    linarith
  have h₂ : x-1 ≠ 0 := by
    intro h
    exact h₁ (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
  rw [div_pow, mul_pow, hroot, hroot, hroot]
  field_simp [hx₀, h₁, h₂] <;> ring

/-- On either open slit branch of the overlap the phase is locally constant. -/
theorem edge_phase_eventually (x : ℂ) (hx : x.re < 0) (hcut : x ∈ slitPlane) :
    edgePhase =ᶠ[𝓝 x] (fun _ => edgePhase x) := by
  have h₁ : 0 < (1-x).re := by simp only [sub_re, one_re]; linarith
  have hx₁ : (x-1 : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [one_re] at he
    linarith
  have h₂ : 0 < (x/(x-1)).re := by
    rw [div_re]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    have hn := normSq_pos.mpr hx₁
    exact add_pos_of_pos_of_nonneg
      (div_pos (mul_pos_of_neg_of_neg hx (by linarith)) hn)
      (div_nonneg (mul_self_nonneg _) hn.le)
  have hNum : ContinuousAt (fun w : ℂ => w^(1/2 : ℂ)) x :=
    continuousAt_cpow_const hcut
  have hFirst : ContinuousAt (fun w : ℂ => (1-w)^(1/2 : ℂ)) x :=
    (continuousAt_cpow_const (mem_slitPlane_iff.mpr (Or.inl h₁))).comp
      (f := fun w : ℂ => 1-w) (continuousAt_const.sub continuousAt_id)
  have hSecond : ContinuousAt (fun w : ℂ => (w/(w-1))^(1/2 : ℂ)) x :=
    (continuousAt_cpow_const (mem_slitPlane_iff.mpr (Or.inl h₂))).comp
      (f := fun w : ℂ => w/(w-1))
      (continuousAt_id.div (continuousAt_id.sub continuousAt_const) hx₁)
  have hPower (w : ℂ) (hw : 0 < w.re) : w^(1/2 : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl hw)))]
    exact exp_ne_zero _
  have hCont : ContinuousAt edgePhase x :=
    hNum.div (hFirst.mul hSecond) (mul_ne_zero (hPower _ h₁) (hPower _ h₂))
  have hphase := edge_phase_sq x hx
  have hNe : edgePhase x ≠ -edgePhase x := by
    intro h
    have hZero : 2 * edgePhase x = 0 := by linear_combination h
    have he := (mul_eq_zero.mp hZero).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    norm_num [he] at hphase
  have hNear : ∀ᶠ w in 𝓝 x, edgePhase w ≠ -edgePhase x :=
    hCont.eventually (isOpen_compl_singleton.mem_nhds hNe)
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hx, hNear] with w hw hn
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((edge_phase_sq w hw).trans hphase.symm)).resolve_right hn

/-- The transformed quotient uses the literal edge scale and the auxiliary
Euler basis. Its only branch factor is the locally constant phase above. -/
theorem edge_quotient_pfaff (x : ℂ) (hx : x.re < 0)
    (hLower : euler (1/48) (17/48) (1/2) (x/(x-1)) ≠ 0) :
    Chart.edge.quotient x = edgePhase x *
      ((Chart.edge.diskScale : ℂ) * (x/(x-1))^(1/2 : ℂ) *
        euler (25/48) (41/48) (3/2) (x/(x-1)) /
        euler (1/48) (17/48) (1/2) (x/(x-1))) := by
  have hRows := edge_euler_pfaff x (hx.trans zero_lt_one)
  have hExp : 1 - (Chart.edge.c : ℂ) = 1/2 := by norm_num [Chart.c, Chart.order]
  have hx₀ : x ≠ 0 := by intro h; simpa [h] using hx
  have hD : (1-x : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [one_re] at he
    linarith
  have hS : x/(x-1) ≠ 0 :=
    div_ne_zero hx₀ (fun h => hD (sub_eq_zero.mpr (sub_eq_zero.mp h).symm))
  have hPow (w r : ℂ) (hw : w ≠ 0) : w^r ≠ 0 := by
    rw [cpow_def_of_ne_zero hw]
    exact exp_ne_zero _
  have hShift : (1-x)^(-(25/48 : ℂ)) =
      (1-x)^(-(1/48 : ℂ)) / (1-x)^(1/2 : ℂ) := by
    rw [← cpow_sub _ _ hD]
    congr 1
    ring
  have hA := hPow (1-x) (-(1/48 : ℂ)) hD
  have hB := hPow (1-x) (1/2 : ℂ) hD
  have hC := hPow (x/(x-1)) (1/2 : ℂ) hS
  rw [Chart.quotient, hExp, hRows.1, hRows.2, hShift, edgePhase]
  generalize (1-x)^(-(1/48 : ℂ)) = A at hA ⊢
  generalize (1-x)^(1/2 : ℂ) = B at hB ⊢
  generalize (x/(x-1))^(1/2 : ℂ) = C at hC ⊢
  field_simp [hLower, hA, hB, hC] <;> ring

end Bolza.NativeChamberSchwarzVertexRows

#print axioms Bolza.NativeChamberSchwarzVertexRows.euler_swap
#print axioms Bolza.NativeChamberSchwarzVertexRows.edge_euler_pfaff
#print axioms Bolza.NativeChamberSchwarzVertexRows.edge_phase_sq
#print axioms Bolza.NativeChamberSchwarzVertexRows.edge_phase_eventually
#print axioms Bolza.NativeChamberSchwarzVertexRows.edge_quotient_pfaff
