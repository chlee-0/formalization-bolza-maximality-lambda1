/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Bolza.LocalMaximalityNegativeApprox
open Topology Filter Set
open scoped ContDiff
local notation "θ" => Real.smoothTransition

def profile (s : ℝ) : ℝ := θ s+s*deriv θ s

theorem theta_deriv_left {s : ℝ} (hs : s<0) : deriv θ s=0 := by
  have he : θ =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [eventually_lt_nhds hs] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  simpa using he.deriv_eq

theorem theta_deriv_right {s : ℝ} (hs : 1<s) : deriv θ s=0 := by
  have he : θ =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  simpa using he.deriv_eq

theorem profile_left {s : ℝ} (hs : s≤0) : profile s=0 := by
  rcases lt_or_eq_of_le hs with h|rfl
  · simp [profile,Real.smoothTransition.zero_of_nonpos h.le,theta_deriv_left h]
  · simp [profile]

theorem profile_right {s : ℝ} (hs : 1<s) : profile s=1 := by
  simp [profile,Real.smoothTransition.one_of_one_le hs.le,theta_deriv_right hs]

theorem profile_bound : ∃ C : NNReal,∀ s,‖profile s‖≤(C : ℝ) := by
  have hc : Continuous profile :=
    Real.smoothTransition.continuous.add (continuous_id.mul
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := profile) hc.continuousOn
  refine ⟨⟨max 1 B,le_trans zero_le_one (le_max_left _ _)⟩,?_⟩
  intro s
  by_cases hl : s≤0
  · rw [profile_left hl,norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  by_cases hr : 1<s
  · rw [profile_right hr,norm_one]
    exact le_max_left _ _
  exact (hB s ⟨(not_le.mp hl).le,(not_lt.mp hr)⟩).trans (le_max_right _ _)

def trunc (n : ℕ) (t : ℝ) : ℝ := t*θ (-((n : ℝ)+1)*t)

theorem trunc_C1 (n : ℕ) : ContDiff ℝ 1 (trunc n) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem trunc_zero (n : ℕ) : trunc n 0=0 := by simp [trunc]

theorem trunc_deriv (n : ℕ) (t : ℝ) : deriv (trunc n) t=profile (-((n : ℝ)+1)*t) := by
  have hi := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (-((n : ℝ)+1)*t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul (-((n : ℝ)+1)))
  have hh := (hasDerivAt_id t).mul hi
  change HasDerivAt (trunc n) _ t at hh
  rw [hh.deriv,profile]
  simp only [Function.comp_apply,id_eq]
  ring

theorem trunc_domination (n : ℕ) (t : ℝ) : ‖trunc n t‖≤‖min t 0‖ := by
  by_cases h : t≤0
  · rw [min_eq_left h,trunc,norm_mul]
    have hb : ‖θ (-((n : ℝ)+1)*t)‖≤1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg t)
  · have hp : 0≤t := (not_le.mp h).le
    have ha : -((n : ℝ)+1)*t≤0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0≤(n : ℝ)+1)) hp
    simp only [trunc,Real.smoothTransition.zero_of_nonpos ha,mul_zero,min_eq_right hp,norm_zero,le_refl]

theorem large_argument {t : ℝ} (ht : t<0) :
    ∀ᶠ n : ℕ in atTop,1 < -((n : ℝ)+1)*t := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(-t))
  have hp : 0 < -t := neg_pos.mpr ht
  have hN' : 1 < (N : ℝ)*(-t) := (div_lt_iff₀ hp).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ)≤(n : ℝ) := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hn' hp.le]

theorem trunc_tendsto (t : ℝ) : Tendsto (fun n => trunc n t) atTop (𝓝 (min t 0)) := by
  by_cases h : t<0
  · apply tendsto_const_nhds.congr'
    filter_upwards [large_argument h] with n hn
    rw [trunc,Real.smoothTransition.one_of_one_le hn.le,min_eq_left h.le,mul_one]
  · have hp : 0≤t := not_lt.mp h
    have he (n : ℕ) : trunc n t=0 := by
      have ha : -((n : ℝ)+1)*t≤0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0≤(n : ℝ)+1)) hp
      rw [trunc,Real.smoothTransition.zero_of_nonpos ha,mul_zero]
    simpa only [he,min_eq_right hp] using (tendsto_const_nhds (x := (0 : ℝ)))

theorem derivative_tendsto (t : ℝ) : Tendsto (fun n => deriv (trunc n) t) atTop
    (𝓝 (if t<0 then 1 else 0)) := by
  by_cases h : t<0
  · apply tendsto_const_nhds.congr'
    filter_upwards [large_argument h] with n hn
    rw [trunc_deriv,profile_right hn,if_pos h]
  · have hp : 0≤t := not_lt.mp h
    have he (n : ℕ) : deriv (trunc n) t=0 := by
      rw [trunc_deriv,profile_left]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0≤(n : ℝ)+1)) hp
    simpa only [he,if_neg h] using (tendsto_const_nhds (x := (0 : ℝ)))
end Bolza.LocalMaximalityNegativeApprox

run_cmd do
  for n in [``Bolza.LocalMaximalityNegativeApprox.profile,
    ``Bolza.LocalMaximalityNegativeApprox.theta_deriv_left,
    ``Bolza.LocalMaximalityNegativeApprox.theta_deriv_right,
    ``Bolza.LocalMaximalityNegativeApprox.profile_left,
    ``Bolza.LocalMaximalityNegativeApprox.profile_right,
    ``Bolza.LocalMaximalityNegativeApprox.profile_bound,
    ``Bolza.LocalMaximalityNegativeApprox.trunc,
    ``Bolza.LocalMaximalityNegativeApprox.trunc_C1,
    ``Bolza.LocalMaximalityNegativeApprox.trunc_zero,
    ``Bolza.LocalMaximalityNegativeApprox.trunc_deriv,
    ``Bolza.LocalMaximalityNegativeApprox.trunc_domination,
    ``Bolza.LocalMaximalityNegativeApprox.large_argument,
    ``Bolza.LocalMaximalityNegativeApprox.trunc_tendsto,
    ``Bolza.LocalMaximalityNegativeApprox.derivative_tendsto] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
