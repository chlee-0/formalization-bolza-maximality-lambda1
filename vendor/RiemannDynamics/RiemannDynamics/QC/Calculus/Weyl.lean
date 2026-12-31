/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
/- Modified for the Bolza formalization from RiemannDynamics at b3fa37cc0f18. -/
import RiemannDynamics.QC.Defs.Analytic
import RiemannDynamics.QC.LengthArea.Mollification
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Quasiconformal calculus: Weyl's lemma

A `1`-quasiconformal map is conformal. In the analytic formulation: an `IsQCAnalytic` map whose
Beltrami coefficient vanishes (`b.μ = 0`) is holomorphic. The Beltrami equation `∂̄f = b.μ · ∂f`
then reads `∂̄f = 0` almost everywhere, and a `W^{1,2}_loc` solution of `∂̄f = 0` is holomorphic —
this is **Weyl's lemma** (hypoellipticity of the Cauchy–Riemann operator `∂̄`).
-/

open MeasureTheory

namespace RiemannDynamics

-- Pull the weak Cauchy–Riemann identity back along the reflected translation
-- in the convolution, then integrate it against the mollifier.
private theorem convolution_weakCR_eq_zero {ρ : ℂ → ℝ} {gx gy : ℂ → ℂ}
    (hρcont : Continuous ρ) (hρsupp : HasCompactSupport ρ)
    (hgx : LocallyIntegrable gx) (hgy : LocallyIntegrable gy)
    (hcomb : ∀ᵐ w ∂(volume : Measure ℂ), gx w + Complex.I * gy w = 0) (z : ℂ) :
    convolution ρ gx (ContinuousLinearMap.lsmul ℝ ℝ) volume z
      + Complex.I * convolution ρ gy (ContinuousLinearMap.lsmul ℝ ℝ) volume z = 0 := by
  have hmp : MeasurePreserving (fun t : ℂ => z - t) volume volume :=
    (volume : Measure ℂ).measurePreserving_sub_left z
  have hshift : ∀ᵐ t ∂(volume : Measure ℂ), gx (z - t) + Complex.I * gy (z - t) = 0 :=
    hmp.quasiMeasurePreserving.ae (p := fun w => gx w + Complex.I * gy w = 0) hcomb
  let Fx : ℂ → ℂ := fun t => ρ t • gx (z - t)
  let Fy : ℂ → ℂ := fun t => ρ t • gy (z - t)
  have hexx : ConvolutionExists ρ gx (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hρsupp.convolutionExists_left _ hρcont hgx
  have hexy : ConvolutionExists ρ gy (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hρsupp.convolutionExists_left _ hρcont hgy
  have hix : Integrable Fx volume := hexx z
  have hiy : Integrable (fun t => Complex.I * Fy t) volume := (hexy z).const_mul Complex.I
  change (∫ t, Fx t) + Complex.I * (∫ t, Fy t) = 0
  rw [← integral_const_mul Complex.I Fy, ← integral_add hix hiy]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hshift] with t ht
  change ρ t • gx (z - t) + Complex.I * (ρ t • gy (z - t)) = 0
  rw [mul_smul_comm, ← smul_add, ht, smul_zero]

private theorem differentiableOn_mollification_of_weakCR {f gx gy : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hρsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρsupp : HasCompactSupport ρ)
    (hf : LocallyIntegrable f) (hgx : LocallyIntegrable gx) (hgy : LocallyIntegrable gy)
    (hwgx : HasWeakDirDeriv 1 gx f Set.univ) (hwgy : HasWeakDirDeriv Complex.I gy f Set.univ)
    (hcomb : ∀ᵐ w ∂(volume : Measure ℂ), gx w + Complex.I * gy w = 0) :
    DifferentiableOn ℂ (convolution ρ f (ContinuousLinearMap.lsmul ℝ ℝ) volume) Set.univ := by
  let g : ℂ → ℂ := convolution ρ f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  change DifferentiableOn ℂ g Set.univ
  have hgsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    hρsupp.contDiff_convolution_left _ hρsm hf
  have hgdiff : DifferentiableOn ℝ g Set.univ :=
    (hgsmooth.differentiable (by simp)).differentiableOn
  refine (differentiableOn_iff_dzbar_eq_zero isOpen_univ hgdiff).mpr ?_
  intro z _
  have hx : (fderiv ℝ g z) (1 : ℂ) =
      convolution ρ gx (ContinuousLinearMap.lsmul ℝ ℝ) volume z :=
    fderiv_convolution_normed_apply_eq hwgx hf hgx hρsm hρsupp z
  have hy : (fderiv ℝ g z) Complex.I =
      convolution ρ gy (ContinuousLinearMap.lsmul ℝ ℝ) volume z :=
    fderiv_convolution_normed_apply_eq hwgy hf hgy hρsm hρsupp z
  rw [dzbar, hx, hy, convolution_weakCR_eq_zero hρsm.continuous hρsupp hgx hgy hcomb z,
    mul_zero]

/-- **Weyl's lemma (`1`-quasiconformal ⇒ conformal).** An analytic-quasiconformal map with
vanishing Beltrami coefficient is holomorphic. With `b.μ = 0` the Beltrami equation gives
`∂̄f = 0` almost everywhere; the `W^{1,2}_loc` regularity of `f` then upgrades this weak equation
to genuine holomorphy. The argument mollifies `f`: each mollification is `C^∞` with `∂̄ = 0`
(the weak derivative `∂̄f = 0` convolves to a pointwise zero), hence holomorphic, and the
mollifications converge to `f` locally uniformly, so the limit `f` is holomorphic. -/
theorem weyl_lemma {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (hμ : b.μ = 0) :
    Differentiable ℂ f := by
  classical
  -- ===== Basic data from `IsQCAnalytic f b`. =====
  have hfcont : Continuous f := hf.1.1.continuous
  have hfloc : MeasureTheory.LocallyIntegrable f := hfcont.locallyIntegrable
  have hdiff : ∀ᵐ z, DifferentiableAt ℝ f z := IsQCAnalytic.ae_differentiableAt hf
  -- The weak gradient `(gx, gy)` of `f` from `MemW12loc f`, both `L²_loc`.
  obtain ⟨_hLp, gx, gy, ⟨hwgx, hwgy⟩, hmgx, hmgy⟩ := hf.2.1
  have hLpgx : MemLpLocOn gx 2 Set.univ := hmgx
  have hLpgy : MemLpLocOn gy 2 Set.univ := hmgy
  -- `L²_loc ⟹ L¹_loc ⟹ LocallyIntegrable`.
  have memLpLoc_to_loc : ∀ {g : ℂ → ℂ}, MemLpLocOn g 2 Set.univ →
      MeasureTheory.LocallyIntegrable g := by
    intro g hg
    rw [← locallyIntegrableOn_univ, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro k hk
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict k) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    have hmem1 : MeasureTheory.MemLp g 1 (MeasureTheory.volume.restrict k) :=
      (hg k (Set.subset_univ _) hk).mono_exponent (by norm_num)
    exact MeasureTheory.memLp_one_iff_integrable.mp hmem1
  have hgxLI : MeasureTheory.LocallyIntegrable gx := memLpLoc_to_loc hLpgx
  have hgyLI : MeasureTheory.LocallyIntegrable gy := memLpLoc_to_loc hLpgy
  have hgxloc : MeasureTheory.LocallyIntegrableOn gx Set.univ :=
    locallyIntegrableOn_univ.mpr hgxLI
  have hgyloc : MeasureTheory.LocallyIntegrableOn gy Set.univ :=
    locallyIntegrableOn_univ.mpr hgyLI
  -- ===== The Beltrami equation with `b.μ = 0`: `∂̄f = 0` a.e. =====
  have hbel : ∀ᵐ z, dzbar f z = 0 := by
    filter_upwards [hf.2.2] with z hz
    rw [hz, hμ]; simp
  -- a.e.: `(fderiv f z) 1 = gx z`, `(fderiv f z) I = gy z`.
  have haex : ∀ᵐ z, (fderiv ℝ f z) (1 : ℂ) = gx z :=
    fderiv_ae_eq_weakDirDeriv hwgx hgxloc hdiff (Or.inl rfl) hfloc
  have haey : ∀ᵐ z, (fderiv ℝ f z) Complex.I = gy z :=
    fderiv_ae_eq_weakDirDeriv hwgy hgyloc hdiff (Or.inr rfl) hfloc
  -- a.e.: `gx z + I • gy z = 0` (the weak `∂̄f = 0` rewritten through the partials).
  have hcomb : ∀ᵐ z, gx z + Complex.I * gy z = 0 := by
    filter_upwards [hbel, haex, haey] with z hz hx hy
    have : dzbar f z = (1 / 2 : ℂ) * (gx z + Complex.I * gy z) := by
      rw [dzbar, hx, hy]
    rw [this] at hz
    have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h h2
    · exact h
  -- ===== Mollifier sequence `φ n` with `rOut → 0`. =====
  set φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    { rIn := 1 / (n + 2), rOut := 2 / (n + 2),
      rIn_pos := by positivity,
      rIn_lt_rOut := by
        rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num } with hφdef
  have hφrout : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      exact Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [hφdef] using this
  -- The normed bumps and the mollifications.
  set ρ : ℕ → ℂ → ℝ := fun n => (φ n).normed MeasureTheory.volume with hρ
  set fn : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution (ρ n) f
    (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume with hfn
  have hρsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n =>
    (φ n).contDiff_normed (n := ⊤)
  have hρsupp : ∀ n, HasCompactSupport (ρ n) := fun n => (φ n).hasCompactSupport_normed
  -- Each mollification satisfies the Cauchy–Riemann equation.
  have hfn_holo : ∀ n, DifferentiableOn ℂ (fn n) Set.univ := fun n =>
    differentiableOn_mollification_of_weakCR (hρsm n) (hρsupp n) hfloc
      hgxLI hgyLI hwgx hwgy hcomb
  -- ===== `fn n → f` locally uniformly on `univ`. =====
  have hTLU : TendstoLocallyUniformlyOn fn f Filter.atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_univ]
    refine tendstoLocallyUniformly_of_forall_exists_nhds (fun x => ?_)
    -- A compact neighborhood `closedBall x 1`, with uniform-continuity modulus on `closedBall x 2`.
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    -- `f` is uniformly continuous on the compact `closedBall x 2`.
    have hUC : UniformContinuousOn f (Metric.closedBall x 2) :=
      (isCompact_closedBall x 2).uniformContinuousOn_of_continuous hfcont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε2 : (0 : ℝ) < ε / 2 := by positivity
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) hε2
    -- For `rOut < min δ 1`, the convolution estimate `dist_convolution_le` applies.
    have hev : ∀ᶠ n in Filter.atTop, (φ n).rOut < min δ 1 := by
      have := hφrout.eventually (eventually_lt_nhds (show (0 : ℝ) < min δ 1 by positivity))
      filter_upwards [this] with n hn using hn
    filter_upwards [hev] with n hn z hz
    -- `(φ n).rOut ≤ 1` and `(φ n).rOut ≤ δ`.
    have hrout_le_one : (φ n).rOut ≤ 1 := (lt_of_lt_of_le hn (min_le_right δ 1)).le
    have hrout_le_δ : (φ n).rOut ≤ δ := (lt_of_lt_of_le hn (min_le_left δ 1)).le
    -- Apply `dist_convolution_le` with `R = (φ n).rOut`, `z₀ = f z`.
    have hsupp : Function.support (ρ n) ⊆ Metric.ball (0 : ℂ) (φ n).rOut := by
      rw [hρ, (φ n).support_normed_eq]
    have hnf : ∀ y, 0 ≤ ρ n y := fun y => (φ n).nonneg_normed y
    have hintf : ∫ y, ρ n y ∂MeasureTheory.volume = 1 := (φ n).integral_normed
    have hclose : ∀ y ∈ Metric.ball z (φ n).rOut, dist (f y) (f z) ≤ ε / 2 := by
      intro y hy
      -- `z ∈ closedBall x 1`, `y ∈ ball z rOut ⊆ ball z 1`, so both in `closedBall x 2`.
      have hzmem : z ∈ Metric.closedBall x 2 :=
        Metric.closedBall_subset_closedBall (by norm_num) hz
      rw [Metric.mem_ball] at hy
      have hymem : y ∈ Metric.closedBall x 2 := by
        rw [Metric.mem_closedBall] at hz ⊢
        calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
          _ ≤ (φ n).rOut + 1 := by gcongr
          _ ≤ 1 + 1 := by gcongr
          _ = 2 := by norm_num
      exact (hδ y hymem z hzmem (hy.trans_le hrout_le_δ)).le
    -- `dist (f z) ((ρ n ⋆ f) z) ≤ ε/2 < ε`.
    calc dist (f z) (fn n z)
        = dist (fn n z) (f z) := dist_comm _ _
      _ ≤ ε / 2 := dist_convolution_le hε2.le hsupp hnf hintf
            hfcont.aestronglyMeasurable hclose
      _ < ε := by linarith
  -- ===== Conclusion: locally uniform limit of holomorphic functions is holomorphic. =====
  have hdiffOn : DifferentiableOn ℂ f Set.univ :=
    hTLU.differentiableOn (Filter.Eventually.of_forall hfn_holo) isOpen_univ
  rw [← differentiableOn_univ]
  exact hdiffOn

end RiemannDynamics
