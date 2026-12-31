/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Factoring a simple holomorphic germ as the coordinate times a continuous power. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.LocalRootFactor

open Filter Metric Set Topology

private theorem dslope_mul {f : ℂ → ℂ} (h0 : f 0 = 0) (w : ℂ) :
    w * dslope f 0 w = f w := by
  simpa only [sub_zero, smul_eq_mul, h0] using sub_smul_dslope f 0 w

/-- A change of centered holomorphic coordinate with nonzero derivative contributes a
single-valued root factor on a sufficiently small disk. -/
theorem exists_local_root_factor (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ ε > 0, ∃ G : ℂ → ℂ, ContinuousOn G (ball 0 ε) ∧
      ∀ w ∈ ball 0 ε, G w ≠ 0 ∧ f w = w * (G w) ^ n := by
  let a := deriv f 0
  let K (w : ℂ) := dslope f 0 w / a
  have hKa : K 0 = 1 := by
    change dslope f 0 0 / deriv f 0 = 1
    rw [dslope_same, div_self hd]
  have hK₀ : ContinuousAt K 0 :=
    (continuousAt_dslope_same.mpr hf.differentiableAt).div_const a
  have hK_mem : ∀ᶠ w : ℂ in 𝓝 0, K w ∈ Complex.slitPlane := by
    apply hK₀.preimage_mem_nhds
    rw [hKa]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually_continuousAt).and hK_mem :
      {w : ℂ | ContinuousAt f w ∧ K w ∈ Complex.slitPlane} ∈ 𝓝 (0 : ℂ))
  have hds : ContinuousOn (dslope f 0) (ball 0 ε) := by
    apply (continuousOn_dslope (ball_mem_nhds _ hε)).mpr
    exact ⟨fun _ hw => (hsub hw).1.continuousWithinAt, hf.differentiableAt⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hc
    exact hd hc.symm
  let G (w : ℂ) := c * Complex.exp (Complex.log (K w) / (n : ℂ))
  have hlog : ContinuousOn (fun w : ℂ => Complex.log (K w)) (ball 0 ε) :=
    (hds.div_const a).clog (fun _ hw => (hsub hw).2)
  refine ⟨ε, hε, G, continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
    (hlog.div_const (n : ℂ))), fun w hw => ⟨mul_ne_zero hc0 (Complex.exp_ne_zero _), ?_⟩⟩
  have hpow : G w ^ n = dslope f 0 w := by
    change (c * Complex.exp (Complex.log (K w) / (n : ℂ))) ^ n = dslope f 0 w
    rw [mul_pow, hc, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
      Complex.exp_log (Complex.slitPlane_ne_zero (hsub hw).2)]
    change a * (dslope f 0 w / a) = _
    have ha : a ≠ 0 := hd
    rw [mul_comm, div_mul_cancel₀ _ ha]
  rw [hpow, dslope_mul h0]

end Bolza.R2EOctagonBelyiSide.LocalRootFactor
