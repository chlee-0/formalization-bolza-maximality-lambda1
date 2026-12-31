/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DSlope

/-! An entire function with a locally invertible reciprocal germ at infinity is affine. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftAffineGrowth

open Filter Topology Set Bornology

theorem tendsto_div_of_reciprocal_germ {f g : ℂ → ℂ}
    (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0)
    (hrel : (fun z => g z⁻¹) =ᶠ[cobounded ℂ] fun z => (f z)⁻¹) :
    Tendsto (fun z => f z / z) (cobounded ℂ) (𝓝 (deriv g 0)⁻¹) := by
  have hc : ContinuousAt (dslope g 0) 0 := continuousAt_dslope_same.mpr hg
  have ht : Tendsto (fun z : ℂ => dslope g 0 z⁻¹) (cobounded ℂ) (𝓝 (deriv g 0)) := by
    rw [← dslope_same]
    exact hc.tendsto.comp tendsto_inv₀_cobounded
  refine (ht.inv₀ hg').congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ), hrel] with z hz he
  change g z⁻¹ = (f z)⁻¹ at he
  rw [dslope_of_ne g (inv_ne_zero hz), slope_def_field, hg0, sub_zero, sub_zero, he]
  rw [inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]

theorem affine_of_reciprocal_germ {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0)
    (hrel : (fun z => g z⁻¹) =ᶠ[cobounded ℂ] fun z => (f z)⁻¹) :
    ∀ z, f z = (deriv g 0)⁻¹ * z + f 0 := by
  have ht := tendsto_div_of_reciprocal_germ hg hg0 hg' hrel
  have hzero : Tendsto (fun z : ℂ => f 0 / z) (cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := f 0)).mul (tendsto_inv₀_cobounded (α := ℂ))
  have hsl : Tendsto (dslope f 0) (cobounded ℂ) (𝓝 (deriv g 0)⁻¹) := by
    have hdiff : Tendsto (fun z => f z / z - f 0 / z) (cobounded ℂ) (𝓝 (deriv g 0)⁻¹) := by
      simpa only [sub_zero] using ht.sub hzero
    refine hdiff.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    rw [dslope_of_ne f hz, slope_def_field, sub_zero, sub_div]
  have hfull : Differentiable ℂ (dslope f 0) :=
    fun z => ((hf.analyticAt z).dslope 0).differentiableAt
  rw [Metric.cobounded_eq_cocompact] at hsl
  intro z
  have h := sub_smul_dslope f 0 z
  rw [sub_zero, smul_eq_mul, hfull.apply_eq_of_tendsto_cocompact z hsl, mul_comm] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

end Bolza.SpectralTrace.NativeDeckLiftAffineGrowth
