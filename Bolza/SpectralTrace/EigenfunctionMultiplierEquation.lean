/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
public import Bolza.SpectralTrace.EigenfunctionMultiplierAverage
public import Bolza.SpectralTrace.EigenfunctionMultiplierOrigin
import Bolza.SpectralTrace.EigenfunctionMultiplierPolarDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierEquation

open Complex InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped UpperHalfPlane
open EigenfunctionMultiplierDisk EigenfunctionMultiplierAverage
open EigenfunctionMultiplierPolarDeriv EigenfunctionMultiplierOrigin
open Real

def coefficient (eigenvalue : ℂ) (t : ℝ) : ℂ :=
  -(4 / (1 - (t : ℂ) ^ 2) ^ 2) * eigenvalue

theorem coefficient_continuousOn (eigenvalue : ℂ) {s : ℝ} (hs : s < 1) :
    ContinuousOn (coefficient eigenvalue) (Icc 0 s) := by
  unfold coefficient
  refine ((continuousOn_const.div ((continuousOn_const.sub
    (Complex.continuous_ofReal.continuousOn.pow 2)).pow 2) ?_).neg).mul continuousOn_const
  intro t ht
  have hsq : t ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ ht.1 zero_le_one).mpr (ht.2.trans_lt hs)
  have h : (1 - t ^ 2 : ℝ) ≠ 0 := (sub_pos.mpr hsq).ne'
  change ((1 - (t : ℂ) ^ 2) ^ 2) ≠ 0
  exact pow_ne_zero _ (by exact_mod_cast h)

theorem angular_integral_second_zero {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (∫ θ in (0 : ℝ)..(2 * π), deriv (deriv (F ∘ circleMap 0 t)) θ) = 0 := by
  have ha (θ : ℝ) : ContDiffAt ℝ 2 F (circleMap 0 t θ) :=
    hF.contDiffAt (isOpen_ball.mem_nhds (circle_mem_disk ht θ))
  have hA : ContDiff ℝ 2 (F ∘ circleMap 0 t) :=
    contDiff_iff_contDiffAt.mpr fun θ => (ha θ).comp θ (contDiff_circleMap 0 t).contDiffAt
  have hA' : ContDiff ℝ 1 (deriv (F ∘ circleMap 0 t)) := hA.deriv'
  have hder (θ : ℝ) : deriv (F ∘ circleMap 0 t) θ =
      fderiv ℝ F (circleMap 0 t θ) (circleMap 0 t θ * I) := by
    exact (((ha θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_circleMap 0 t θ)).deriv
  have hi : IntervalIntegrable (deriv (deriv (F ∘ circleMap 0 t))) volume 0 (2 * π) :=
    (hA'.continuous_deriv (by norm_num)).intervalIntegrable 0 (2 * π)
  have hP : circleMap 0 t (2 * π) = circleMap 0 t 0 := by
    simpa only [zero_add] using periodic_circleMap 0 t 0
  rw [intervalIntegral.integral_deriv_eq_sub (fun θ _ => hA'.differentiable one_ne_zero θ) hi]
  simp only [hder, hP, sub_self]

private theorem radial_derivs_integrable {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht' : t ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (fun θ => deriv (fun s => F (circleMap 0 s θ)) t) volume 0 (2 * π) ∧
      IntervalIntegrable (fun θ => deriv (deriv fun s => F (circleMap 0 s θ)) t)
        volume 0 (2 * π) := by
  let G := fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2)
  have hslice : ({t} : Set ℝ) ×ˢ uIcc 0 (2 * π) ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ :=
    fun p hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ ht', mem_univ _⟩
  have hJ : ContDiffOn ℝ 2 G (Ioo (-1 : ℝ) 1 ×ˢ univ) := joint_contDiff hF
  have hopen : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hi₁ : IntervalIntegrable (fun θ => deriv (fun s => F (circleMap 0 s θ)) t)
      volume 0 (2 * π) := by
    have he : (fun θ => deriv (fun s => F (circleMap 0 s θ)) t) =
        fun θ => fderiv ℝ G (t, θ) (1, 0) := by
      funext θ
      have hp : (t, θ) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht', mem_univ _⟩
      have hG : DifferentiableAt ℝ G (t, θ) :=
        (hJ.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
      have hpath : HasDerivAt (fun s : ℝ => (s, θ)) ((1, 0) : ℝ × ℝ) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
      exact (hG.hasFDerivAt.comp_hasDerivAt t hpath).deriv
    rw [he]
    exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hopen
      (hJ.of_le (by norm_num)) hslice).1
  exact ⟨hi₁, (TauCeti.hasDerivAt_deriv_intervalIntegral_of_contDiffOn hopen hJ hslice).1⟩

theorem radial_of_euclidean {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a : ℂ}
    (hΔ : ∀ θ : ℝ, Δ F (circleMap 0 t θ) = a * F (circleMap 0 t θ)) :
    deriv (deriv (circleAverage F 0)) t + t⁻¹ • deriv (circleAverage F 0) t =
      a • circleAverage F 0 t := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hFθ (θ : ℝ) : ContDiffAt ℝ 2 F (circleMap 0 t θ) :=
    hF.contDiffAt (isOpen_ball.mem_nhds (circle_mem_disk ht' θ))
  obtain ⟨hi₁, hi₂⟩ := radial_derivs_integrable hF ht'
  have hiθ : IntervalIntegrable (fun θ => deriv (deriv (F ∘ circleMap 0 t)) θ)
      volume 0 (2 * π) := by
    have hA : ContDiff ℝ 2 (F ∘ circleMap 0 t) :=
      contDiff_iff_contDiffAt.mpr fun θ => (hFθ θ).comp θ (contDiff_circleMap 0 t).contDiffAt
    have hA' : ContDiff ℝ 1 (deriv (F ∘ circleMap 0 t)) := hA.deriv'
    exact (hA'.continuous_deriv (by norm_num)).intervalIntegrable _ _
  have h :
      (∫ θ in (0 : ℝ)..(2 * π),
        deriv (deriv fun s => F (circleMap 0 s θ)) t +
          t⁻¹ • deriv (fun s => F (circleMap 0 s θ)) t +
          (t ^ 2)⁻¹ • deriv (deriv (F ∘ circleMap 0 t)) θ) =
        ∫ θ in (0 : ℝ)..(2 * π), a * F (circleMap 0 t θ) :=
    intervalIntegral.integral_congr (fun θ _ => (polar_laplacian ht.1 (hFθ θ)).trans (hΔ θ))
  have hsum := intervalIntegral.integral_add (hi₂.add (hi₁.smul t⁻¹)) (hiθ.smul (t ^ 2)⁻¹)
  have hradial := intervalIntegral.integral_add hi₂ (hi₁.smul t⁻¹)
  simp only [Pi.smul_apply] at hsum hradial
  rw [hsum, hradial] at h
  simp only [intervalIntegral.integral_smul, angular_integral_second_zero hF ht',
    smul_zero, add_zero, intervalIntegral.integral_const_mul] at h
  rw [circleAverage_deriv₂ hF ht', circleAverage_deriv hF ht', circleAverage_interval]
  simp only [Complex.real_smul, smul_eq_mul] at h ⊢
  linear_combination ((↑((2 * π)⁻¹ : ℝ) : ℂ)) * h

theorem circleAverage_solvesOn (z : ℍ) {f : ℍ → ℂ} {eigenvalue : ℂ} {R : ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ w ∈ ball z R, TauCeti.UpperHalfPlane.hyperbolicLaplacian f w = eigenvalue * f w) :
    SolvesOn (coefficient eigenvalue) (circleAverage (diskFunction z f) 0) (Ioo 0 (Real.tanh (R / 2))) := by
  intro t ht
  have ht1 := ht.2.trans (Real.tanh_lt_one _)
  apply radial_of_euclidean (diskFunction_contDiffOn z hf) ⟨ht.1, ht1⟩
  intro θ
  let u := circleMap 0 t θ
  have hn : ‖u‖ = t := by
    simp only [u, norm_circleMap_zero, abs_of_pos ht.1]
  have hu : ‖u‖ < 1 := hn.trans_lt ht1
  have hw := (WPDiskEmbedding.fromDisk_ball_iff z u hu R).mpr (hn.trans_lt ht.2)
  have h := (diskLaplacian_pullback z hf hu).trans (he _ hw)
  change -((WPDiskMeanValue.density u)⁻¹) • Δ (diskFunction z f) u =
    eigenvalue * diskFunction z f u at h
  rw [WPDiskMeanValue.density, hn, Complex.real_smul] at h
  have htden : (1 - (t : ℂ) ^ 2) ≠ 0 := by
    have hsq : t ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ ht.1.le zero_le_one).mpr ht1
    have hreal : (1 - t ^ 2 : ℝ) ≠ 0 := (sub_pos.mpr hsq).ne'
    exact_mod_cast hreal
  let b : ℂ := 4 / (1 - (t : ℂ) ^ 2) ^ 2
  have hb : b ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ htden)
  have h' : -b⁻¹ * Δ (diskFunction z f) u = eigenvalue * diskFunction z f u := by
    dsimp only [b]
    push_cast at h
    exact h
  change Δ (diskFunction z f) u = coefficient eigenvalue t * diskFunction z f u
  calc
    _ = (-b) * (-b⁻¹ * Δ (diskFunction z f) u) := by
      rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hb, one_mul]
    _ = _ := by rw [h', ← mul_assoc] <;> rfl

end Bolza.SpectralTrace.EigenfunctionMultiplierEquation
