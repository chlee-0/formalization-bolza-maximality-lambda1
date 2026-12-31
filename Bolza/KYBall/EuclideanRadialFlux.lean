/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EuclideanPolarIntegral
import Bolza.SpectralTrace.EigenfunctionMultiplierEquation
import Bolza.SpectralTrace.EigenfunctionMultiplierPolarDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

noncomputable section

namespace Bolza.KYBall.EuclideanRadialFlux

open Complex InnerProductSpace Laplacian MeasureTheory Metric Real Set
open SpectralTrace.EigenfunctionMultiplierAverage
open SpectralTrace.EigenfunctionMultiplierEquation (angular_integral_second_zero)
open SpectralTrace.EigenfunctionMultiplierPolarDeriv (polar_laplacian)

theorem laplacian_continuousOn {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1)) :
    ContinuousOn (Δ F) (ball 0 1) := by
  exact hF.continuousOn_laplacian isOpen_ball

private theorem ray_integrable {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (fun θ => deriv (fun s => F (circleMap 0 s θ)) t)
      volume 0 (2 * π) ∧
    IntervalIntegrable (fun θ => deriv (deriv fun s => F (circleMap 0 s θ)) t)
      volume 0 (2 * π) := by
  let G := fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2)
  have hG : ContDiffOn ℝ 2 G (Ioo (-1 : ℝ) 1 ×ˢ univ) := joint_contDiff hF
  have hopen : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hslice : ({t} : Set ℝ) ×ˢ uIcc 0 (2 * π) ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ :=
    fun p hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ ht, mem_univ _⟩
  have he : (fun θ => deriv (fun s => F (circleMap 0 s θ)) t) =
      fun θ => fderiv ℝ G (t, θ) (1, 0) := by
    funext θ
    have hmem : (t, θ) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hd : DifferentiableAt ℝ G (t, θ) :=
      (hG.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
    have hp : HasDerivAt (fun s : ℝ => (s, θ)) ((1, 0) : ℝ × ℝ) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hp).deriv
  refine ⟨?_, (TauCeti.hasDerivAt_deriv_intervalIntegral_of_contDiffOn hopen hG hslice).1⟩
  rw [he]
  exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hopen
    (hG.of_le (by norm_num)) hslice).1

theorem derivative_of_flux {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => s • deriv (circleAverage F 0) s)
      (t • circleAverage (Δ F) 0 t) t := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hFθ (θ : ℝ) : ContDiffAt ℝ 2 F (circleMap 0 t θ) :=
    hF.contDiffAt (isOpen_ball.mem_nhds (circle_mem_disk ht' θ))
  obtain ⟨hi₁, hi₂⟩ := ray_integrable hF ht'
  have hiθ : IntervalIntegrable (fun θ => deriv (deriv (F ∘ circleMap 0 t)) θ)
      volume 0 (2 * π) := by
    have hA : ContDiff ℝ 2 (F ∘ circleMap 0 t) :=
      contDiff_iff_contDiffAt.mpr fun θ => (hFθ θ).comp θ (contDiff_circleMap 0 t).contDiffAt
    have hA' : ContDiff ℝ 1 (deriv (F ∘ circleMap 0 t)) := hA.deriv'
    exact (hA'.continuous_deriv (by norm_num)).intervalIntegrable (μ := volume) _ _
  have hp : (∫ θ in (0 : ℝ)..(2 * π),
      deriv (deriv fun s => F (circleMap 0 s θ)) t +
        t⁻¹ • deriv (fun s => F (circleMap 0 s θ)) t +
        (t ^ 2)⁻¹ • deriv (deriv (F ∘ circleMap 0 t)) θ) =
        ∫ θ in (0 : ℝ)..(2 * π), Δ F (circleMap 0 t θ) :=
    intervalIntegral.integral_congr (fun θ _ => polar_laplacian ht.1 (hFθ θ))
  have hsum := intervalIntegral.integral_add (hi₂.add (hi₁.smul t⁻¹)) (hiθ.smul (t ^ 2)⁻¹)
  have hradial := intervalIntegral.integral_add hi₂ (hi₁.smul t⁻¹)
  simp only [Pi.smul_apply] at hsum hradial
  rw [hsum, hradial] at hp
  simp only [intervalIntegral.integral_smul, angular_integral_second_zero hF ht',
    smul_zero, add_zero] at hp
  have hode :
      deriv (deriv (circleAverage F 0)) t + t⁻¹ • deriv (circleAverage F 0) t =
        circleAverage (Δ F) 0 t := by
    rw [circleAverage_deriv₂ hF ht', circleAverage_deriv hF ht', circleAverage_interval]
    rw [← hp, smul_add, smul_smul, smul_smul]
    rw [mul_comm t⁻¹]
  have hs : ContDiffOn ℝ 1 (deriv (circleAverage F 0)) (Ioo (-1 : ℝ) 1) :=
    (circleAverage_contDiffOn hF).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd := ((hs.differentiableOn_one t ht').differentiableAt
    (isOpen_Ioo.mem_nhds ht')).hasDerivAt
  have hmul := congrArg (fun v : ℂ => t • v) hode
  change t • (deriv (deriv (circleAverage F 0)) t +
    t⁻¹ • deriv (circleAverage F 0) t) = t • circleAverage (Δ F) 0 t at hmul
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul] at hmul
  simpa only [id_eq, one_smul, hmul] using (hasDerivAt_id t).fun_smul hd

/-- The divergence identity in the Euclidean coordinate disk. -/
theorem flux_eq_integral {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (2 * π * s) • deriv (circleAverage F 0) s = ∫ u in ball (0 : ℂ) s, Δ F u := by
  have hsub : Icc (0 : ℝ) s ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ ht => ⟨by linarith [ht.1], ht.2.trans_lt hs1⟩
  have hball : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 :=
    fun _ hu => mem_ball.2 ((mem_closedBall.1 hu).trans_lt hs1)
  have hr : ContDiffOn ℝ 1 (deriv (circleAverage F 0)) (Ioo (-1 : ℝ) 1) :=
    (circleAverage_contDiffOn hF).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc : ContinuousOn (fun t => t • deriv (circleAverage F 0) t) (Icc 0 s) :=
    continuousOn_id.smul (hr.continuousOn.mono hsub)
  have hmean : ContinuousOn (circleAverage (Δ F) 0) (Icc 0 s) := by
    refine ((laplacian_continuousOn hF).mono (fun u hu => ?_)).circleAverage fun _ ht => ht.1
    change ‖u - 0‖ ∈ Icc (0 : ℝ) s at hu
    exact hball (mem_closedBall_zero_iff.2 (by simpa only [sub_zero] using hu.2))
  have hi := (continuousOn_id.smul hmean).intervalIntegrable_of_Icc (μ := volume) hs.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hc
    (fun t ht => derivative_of_flux hF ⟨ht.1, ht.2.trans hs1⟩) hi
  simp only [zero_smul, sub_zero] at h
  have hΔ : IntegrableOn (Δ F) (ball (0 : ℂ) s) :=
    (((laplacian_continuousOn hF).mono hball).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  calc
    _ = (2 * π) • (s • deriv (circleAverage F 0) s) := (smul_smul _ _ _).symm
    _ = (2 * π) • (∫ t in (0 : ℝ)..s, t • circleAverage (Δ F) 0 t) :=
      congrArg (fun x : ℂ => (2 * π) • x) h.symm
    _ = ∫ t in (0 : ℝ)..s, (2 * π * t) • circleAverage (Δ F) 0 t := by
      rw [← intervalIntegral.integral_smul]
      simp only [Pi.smul_apply, smul_smul]
    _ = _ := (EuclideanPolarIntegral.integral_eq_circleAverage hs.le hΔ).symm

end Bolza.KYBall.EuclideanRadialFlux
