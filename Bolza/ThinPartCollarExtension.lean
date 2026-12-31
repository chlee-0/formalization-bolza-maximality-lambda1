/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarIntegrals
public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarExtension
open Real MeasureTheory intervalIntegral
open Bolza.ThinPartCollarIntegrals

/-- Actual extension by zero across both boundary circles' radial parameters. -/
def extend (w : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Set.Icc (-w) w).indicator f

def test (w : ℝ) : ℝ → ℝ := extend w (psi w)

/-- Values at the two endpoints are immaterial for weak differentiation. -/
def weakGradient (w : ℝ) : ℝ → ℝ := extend w (deriv (psi w))

theorem extend_inside (w : ℝ) (f : ℝ → ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc (-w) w) : extend w f r = f r := by simp [extend,hr]

theorem extend_outside (w : ℝ) (f : ℝ → ℝ) {r : ℝ}
    (hr : r ∉ Set.Icc (-w) w) : extend w f r = 0 := by simp [extend,hr]

theorem extend_support (w : ℝ) (f : ℝ → ℝ) :
    Function.support (extend w f) ⊆ Set.Icc (-w) w := by
  intro r hr
  by_contra h
  exact hr (extend_outside w f h)

theorem extend_compactSupport (w : ℝ) (f : ℝ → ℝ) : HasCompactSupport (extend w f) := by
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (extend_support w f) isClosed_Icc)

theorem psi_continuous (w : ℝ) : Continuous (psi w) :=
  continuous_iff_continuousAt.mpr (fun r => (psi_derivative w r).continuousAt)

theorem psiPrime_continuous (w : ℝ) : Continuous (deriv (psi w)) := by
  have ht : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr (fun r => (tanh_derivative r).continuousAt)
  have he : deriv (psi w) = fun r =>
      (vPrime w r-(1/2)*v w r*Real.tanh r)/Real.sqrt (Real.cosh r) := by
    funext r; exact (psi_derivative w r).deriv
  rw [he]
  exact ((vPrime_continuous w).sub
    ((continuous_const.mul (v_continuous w)).mul ht)).div
    (Real.continuous_sqrt.comp Real.continuous_cosh)
    (fun r => ne_of_gt (Real.sqrt_pos.mpr (Real.cosh_pos r)))

theorem psi_boundary (w : ℝ) (hw : 0 < w) : psi w (-w) = 0 ∧ psi w w = 0 := by
  simp [psi,(endpoint_zero w hw).1,(endpoint_zero w hw).2]

/-- Endpoint zeros are used here; zero extension of an arbitrary smooth function is not continuous. -/
theorem test_continuous (w : ℝ) (hw : 0 < w) : Continuous (test w) := by
  change Continuous ((Set.Icc (-w) w).indicator (psi w))
  apply Continuous.indicator ?_ (psi_continuous w)
  intro r hr
  rw [frontier_Icc (by linarith : -w ≤ w)] at hr
  rcases Set.mem_insert_iff.mp hr with h | h
  · simpa [h] using (psi_boundary w hw).1
  · have h' : r = w := Set.mem_singleton_iff.mp h
    simpa [h'] using (psi_boundary w hw).2

/-- Genuine unweighted L2 membership of any continuous formula cut off to this compact interval. -/
theorem extend_memLp_two (w : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (extend w f) 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((hf.pow 2).integrableOn_Icc)

theorem test_memLp_two (w : ℝ) : MemLp (test w) 2 volume :=
  extend_memLp_two w (psi w) (psi_continuous w)

theorem weakGradient_memLp_two (w : ℝ) : MemLp (weakGradient w) 2 volume :=
  extend_memLp_two w (deriv (psi w)) (psiPrime_continuous w)

/-- Extension integrals are actual full-line Lebesgue integrals, not formal collar budgets. -/
theorem integral_extend (w : ℝ) (hw : 0 < w) (f : ℝ → ℝ) :
    (∫ r, extend w f r) = ∫ r in -w..w, f r := by
  rw [extend,MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith : -w ≤ w)]

theorem extend_mul (w : ℝ) (f g : ℝ → ℝ) :
    (fun r => extend w f r*g r) = extend w (fun r => f r*g r) := by
  funext r
  by_cases hr : r ∈ Set.Icc (-w) w <;> simp [extend,hr]

theorem extend_square_mul (w : ℝ) (f g : ℝ → ℝ) :
    (fun r => extend w f r^2*g r) = extend w (fun r => f r^2*g r) := by
  funext r
  by_cases hr : r ∈ Set.Icc (-w) w <;> simp [extend,hr]

/-- There is no boundary delta term: both actual traces of psi are zero.
The identity holds for every C1 test, even without requiring compact support. -/
theorem weak_derivative (w : ℝ) (hw : 0 < w) (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ 1 phi) :
    (∫ r, test w r*deriv phi r) = -(∫ r, weakGradient w r*phi r) := by
  change (∫ r, extend w (psi w) r*deriv phi r) =
    -(∫ r, extend w (deriv (psi w)) r*phi r)
  rw [extend_mul,extend_mul,integral_extend w hw,integral_extend w hw]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := psi w) (u' := deriv (psi w)) (v := phi) (v' := deriv phi)
    (a := -w) (b := w) (psi_continuous w).continuousOn hphi.continuous.continuousOn
    (fun r _ => (psi_derivative w r).differentiableAt.hasDerivAt)
    (fun r _ => (hphi.differentiable (by norm_num) r).hasDerivAt)
    ((psiPrime_continuous w).intervalIntegrable (-w) w)
    (hphi.continuous_deriv_one.intervalIntegrable (-w) w)
  simpa only [(psi_boundary w hw).1,(psi_boundary w hw).2,zero_mul,sub_zero,zero_sub] using h

/-- Both factors in the distributional pairing are integrable. -/
theorem weak_pairings_integrable (w : ℝ) (phi : ℝ → ℝ) (hphi : ContDiff ℝ 1 phi) :
    Integrable (fun r => test w r*deriv phi r) volume ∧
    Integrable (fun r => weakGradient w r*phi r) volume := by
  constructor
  · change Integrable (fun r => extend w (psi w) r*deriv phi r) volume
    rw [extend_mul]
    exact (((psi_continuous w).mul hphi.continuous_deriv_one).integrableOn_Icc).integrable_indicator measurableSet_Icc
  · change Integrable (fun r => extend w (deriv (psi w)) r*phi r) volume
    rw [extend_mul]
    exact (((psiPrime_continuous w).mul hphi.continuous).integrableOn_Icc).integrable_indicator measurableSet_Icc

theorem extended_mass (ell w : ℝ) (hw : 0 < w) :
    (∫ r, test w r^2*(ell*Real.cosh r)) = ell*w := by
  change (∫ r, extend w (psi w) r^2*(ell*Real.cosh r)) = _
  rw [extend_square_mul,integral_extend w hw]
  calc
    _ = (∫ r in -w..w, ell*(psi w r^2*Real.cosh r)) := by
      congr 1; funext r; ring
    _ = ell*w := mass_integral ell w hw

theorem extended_energy (ell w : ℝ) (hw : 0 < w) :
    (∫ r, weakGradient w r^2*(ell*Real.cosh r)) =
      ell*(∫ r in -w..w, (deriv (psi w) r)^2*Real.cosh r) := by
  change (∫ r, extend w (deriv (psi w)) r^2*(ell*Real.cosh r)) = _
  rw [extend_square_mul,integral_extend w hw,← intervalIntegral.integral_const_mul]
  congr 1; funext r; ring

theorem extended_moment (ell w : ℝ) (hw : 0 < w) :
    (∫ r, test w r*(ell*Real.cosh r)) = ∫ r in -w..w, ell*psi w r*Real.cosh r := by
  change (∫ r, extend w (psi w) r*(ell*Real.cosh r)) = _
  rw [extend_mul,integral_extend w hw]
  congr 1; funext r; ring

/-- All compactly cut-off continuous formulas are genuinely Lebesgue integrable. -/
theorem extend_integrable (w : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (extend w f) volume :=
  hf.integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- The weighted value and radial-gradient representatives are both actual L2 functions. -/
theorem weighted_L2_fields (w : ℝ) :
    MemLp (fun r => test w r*Real.sqrt (Real.cosh r)) 2 volume ∧
    MemLp (fun r => weakGradient w r*Real.sqrt (Real.cosh r)) 2 volume := by
  constructor
  · change MemLp (fun r => extend w (psi w) r*Real.sqrt (Real.cosh r)) 2 volume
    rw [extend_mul]
    exact extend_memLp_two w _ ((psi_continuous w).mul Real.continuous_cosh.sqrt)
  · change MemLp (fun r => extend w (deriv (psi w)) r*Real.sqrt (Real.cosh r)) 2 volume
    rw [extend_mul]
    exact extend_memLp_two w _ ((psiPrime_continuous w).mul Real.continuous_cosh.sqrt)

/-- In particular, none of the source mass, energy or moment integrals is an undefined integral. -/
theorem weighted_integrands_integrable (ell w : ℝ) :
    Integrable (fun r => test w r^2*(ell*Real.cosh r)) volume ∧
    Integrable (fun r => weakGradient w r^2*(ell*Real.cosh r)) volume ∧
    Integrable (fun r => test w r*(ell*Real.cosh r)) volume := by
  have hc : Continuous (fun r : ℝ => ell*Real.cosh r) := continuous_const.mul Real.continuous_cosh
  constructor
  · change Integrable (fun r => extend w (psi w) r^2*(ell*Real.cosh r)) volume
    rw [extend_square_mul]
    exact extend_integrable w _ (((psi_continuous w).pow 2).mul hc)
  constructor
  · change Integrable (fun r => extend w (deriv (psi w)) r^2*(ell*Real.cosh r)) volume
    rw [extend_square_mul]
    exact extend_integrable w _ (((psiPrime_continuous w).pow 2).mul hc)
  · change Integrable (fun r => extend w (psi w) r*(ell*Real.cosh r)) volume
    rw [extend_mul]
    exact extend_integrable w _ ((psi_continuous w).mul hc)

/-- The radial Fermi-volume divergence is derived from the unweighted weak derivative.
The cosh Jacobian contributes the actual sinh term, with no boundary measure. -/
theorem weighted_weak_derivative (w : ℝ) (hw : 0 < w) (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ 1 phi) :
    (∫ r, test w r*(deriv phi r*Real.cosh r+phi r*Real.sinh r)) =
      -(∫ r, weakGradient w r*(phi r*Real.cosh r)) := by
  have h := weak_derivative w hw (fun r => phi r*Real.cosh r) (hphi.mul Real.contDiff_cosh)
  have hd (r : ℝ) : deriv (fun r => phi r*Real.cosh r) r =
      deriv phi r*Real.cosh r+phi r*Real.sinh r :=
    ((hphi.differentiable (by norm_num) r).hasDerivAt.mul (Real.hasDerivAt_cosh r)).deriv
  simp_rw [hd] at h
  exact h

/-- A nonzero actual value, alongside the exact vanishing boundary traces. -/
theorem test_at_zero (w : ℝ) (hw : 0 < w) : test w 0 = 1 := by
  change extend w (psi w) 0 = 1
  rw [extend_inside w _ (by constructor <;> linarith)]
  simp [psi,v]

/-- Nonvanishing holds in actual Lebesgue L2, not just at a selected point. -/
theorem test_not_ae_zero (w : ℝ) (hw : 0 < w) : ¬test w =ᵐ[volume] 0 := by
  intro h
  have hz : (∫ r, test w r^2*((1:ℝ)*Real.cosh r)) = 0 := by
    calc
      _ = ∫ r : ℝ, (0:ℝ) := integral_congr_ae (h.mono (fun r hr => by simp [hr]))
      _ = 0 := by simp
  rw [extended_mass 1 w hw,one_mul] at hz
  exact (ne_of_gt hw) hz

/-- The already proved strict endpoint now applies to actual full-line zero-extension integrals.
Only the global surface identification and variational admission remain external. -/
theorem zero_extension_rayleigh (lambda ell : ℝ) (hlambda : 0 ≤ lambda)
    (hell : 0 < ell) (hmax : ell ≤ 31/20)
    (hvar : lambda*((∫ r, test ThinPartCollar.width r^2*(ell*Real.cosh r)) -
      (∫ r, test ThinPartCollar.width r*(ell*Real.cosh r))^2/(4*Real.pi)) ≤
      ∫ r, weakGradient ThinPartCollar.width r^2*(ell*Real.cosh r)) :
    0 < (∫ r, test ThinPartCollar.width r^2*(ell*Real.cosh r)) -
      (∫ r, test ThinPartCollar.width r*(ell*Real.cosh r))^2/(4*Real.pi) ∧
      lambda < 3823719/1000000 := by
  have hw : 0 < ThinPartCollar.width := by norm_num [ThinPartCollar.width]
  rw [extended_mass ell _ hw,extended_moment ell _ hw,extended_energy ell _ hw] at hvar
  rw [extended_mass ell _ hw,extended_moment ell _ hw]
  have h := one_dimensional_rayleigh lambda ell hlambda hell hmax (by
    simpa [mass_integral ell _ hw,intervalIntegral.integral_const_mul,mul_assoc] using hvar)
  simpa [mass_integral ell _ hw] using h


end Bolza.ThinPartCollarExtension
