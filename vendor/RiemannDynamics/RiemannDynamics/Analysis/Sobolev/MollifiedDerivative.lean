/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
/- Added in the Bolza source tree relative to RiemannDynamics at b3fa37cc0f18. -/
import RiemannDynamics.Analysis.Sobolev.WeakDeriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Commutation of mollification with the weak directional derivative -/

open MeasureTheory
open scoped ENNReal NNReal

namespace RiemannDynamics

/-- **(A1: mollification commutes with the weak directional derivative.)** If `gv`
is a weak directional derivative of `f` in the real direction `v` (on all of `ℂ`),
then for a smooth compactly supported real mollifier `ρ` the genuine directional
derivative of the (smooth) mollification `ρ ⋆ f` equals the mollification of `gv`:
`(fderiv ℝ (ρ ⋆ f) z) v = (ρ ⋆ gv) z`.

The mollification `ρ ⋆ f` is differentiated by moving the derivative onto the
smooth factor (`HasCompactSupport.hasFDerivAt_convolution_left`):
`(fderiv ℝ (ρ ⋆ f) z) v = ∫ ((fderiv ℝ ρ t) v) • f (z - t) dt`. Substituting
`u = z - t` and setting the test function `φ z (u) := ρ (z - u)` — which is smooth,
compactly supported, and satisfies `(fderiv ℝ (φ z) u) v = -(fderiv ℝ ρ (z - u)) v`
by the chain rule for the affine map `u ↦ z - u` — turns this into
`-∫ ((fderiv ℝ (φ z) u) v) • f u du`. The weak-derivative integration-by-parts
identity `HasWeakDirDeriv` applied to `φ z` rewrites it as `∫ (φ z u) • gv u du =
∫ ρ (z - u) • gv u du`, which is `(ρ ⋆ gv) z` after substituting back. -/
theorem fderiv_convolution_normed_apply_eq {f gv : ℂ → ℂ} {v : ℂ}
    (hv : HasWeakDirDeriv v gv f Set.univ)
    (hf : MeasureTheory.LocallyIntegrable f) (hgv : MeasureTheory.LocallyIntegrable gv)
    {ρ : ℂ → ℝ} (hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρ_supp : HasCompactSupport ρ) (z : ℂ) :
    (fderiv ℝ (MeasureTheory.convolution ρ f
        (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) z) v
      = MeasureTheory.convolution ρ gv
        (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume z := by
  classical
  -- `gv` is not needed beyond the statement's typing role.
  have _hgv := hgv
  -- Abbreviation for the scalar-multiplication bilinear map.
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  -- `ρ` is `C^1` and continuous (specializations of the `C^∞` hypothesis).
  have hρ_one : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) ρ := hρ_smooth.of_le (by exact_mod_cast le_top)
  have hρ_diff : Differentiable ℝ ρ :=
    hρ_one.differentiable (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  -- `fderiv ℝ ρ` has compact support.
  have hdρ_supp : HasCompactSupport (fderiv ℝ ρ) := hρ_supp.fderiv ℝ
  -- (1) Differentiate the mollification onto the smooth factor.
  have hderiv :
      HasFDerivAt (MeasureTheory.convolution ρ f L MeasureTheory.volume)
        (MeasureTheory.convolution (fderiv ℝ ρ) f (L.precompL ℂ) MeasureTheory.volume z) z :=
    HasCompactSupport.hasFDerivAt_convolution_left L hρ_supp hρ_one hf z
  rw [hderiv.fderiv]
  -- (2) Evaluate the vector-valued convolution at `v` and move it inside the integral.
  have hconvexists :
      MeasureTheory.ConvolutionExistsAt (fderiv ℝ ρ) f z (L.precompL ℂ) MeasureTheory.volume :=
    (hdρ_supp.convolutionExists_left (L.precompL ℂ)
      (hρ_one.continuous_fderiv (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))) hf) z
  rw [MeasureTheory.convolution_def,
      ContinuousLinearMap.integral_apply hconvexists.integrable]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]
  -- Now goal: `∫ t, ((fderiv ℝ ρ t) v) • f (z - t) = (ρ ⋆ gv) z`.
  -- (3) Change variables `t ↦ z - t`.
  have hcv :
      (∫ t, ((fderiv ℝ ρ t) v) • f (z - t) ∂MeasureTheory.volume)
        = ∫ u, ((fderiv ℝ ρ (z - u)) v) • f u ∂MeasureTheory.volume := by
    have hself := MeasureTheory.integral_sub_left_eq_self
      (fun t => ((fderiv ℝ ρ t) v) • f (z - t)) MeasureTheory.volume z
    simp only [sub_sub_cancel] at hself
    exact hself.symm
  refine hcv.trans ?_
  -- (4) Chain rule for the test function `φz u := ρ (z - u)`.
  set φz : ℂ → ℝ := fun u => ρ (z - u) with hφz
  have hφz_fderiv : ∀ u, (fderiv ℝ φz u) v = -((fderiv ℝ ρ (z - u)) v) := by
    intro u
    have hsub : HasFDerivAt (fun u : ℂ => z - u) (-ContinuousLinearMap.id ℝ ℂ) u := by
      simpa using (hasFDerivAt_id u).const_sub z
    have hcomp : HasFDerivAt φz
        ((fderiv ℝ ρ (z - u)).comp (-ContinuousLinearMap.id ℝ ℂ)) u :=
      (hρ_diff (z - u)).hasFDerivAt.comp u hsub
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hint_eq :
      (∫ u, ((fderiv ℝ ρ (z - u)) v) • f u ∂MeasureTheory.volume)
        = -∫ u, ((fderiv ℝ φz u) v) • f u ∂MeasureTheory.volume := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    change ((fderiv ℝ ρ (z - u)) v) • f u = -(((fderiv ℝ φz u) v) • f u)
    rw [hφz_fderiv u]
    rw [show (-(fderiv ℝ ρ (z - u)) v) • f u = -(((fderiv ℝ ρ (z - u)) v) • f u)
      from neg_smul _ _, neg_neg]
  rw [hint_eq]
  -- (5) Apply the weak-derivative identity to `φz`.
  have hφz_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φz :=
    hρ_smooth.comp (contDiff_const.sub contDiff_id)
  have hφz_supp : HasCompactSupport φz :=
    hρ_supp.comp_homeomorph (Homeomorph.subLeft z)
  have hwd := hv φz hφz_smooth hφz_supp (Set.subset_univ _)
  rw [hwd, neg_neg]
  -- (6) Recognize the convolution `∫ ρ (z - u) • gv u = (ρ ⋆ gv) z`.
  rw [MeasureTheory.convolution_def, ← MeasureTheory.integral_sub_left_eq_self
      (fun t => (L (ρ t)) (gv (z - t))) MeasureTheory.volume z]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only [hφz, sub_sub_cancel, hL, ContinuousLinearMap.lsmul_apply]

end RiemannDynamics
