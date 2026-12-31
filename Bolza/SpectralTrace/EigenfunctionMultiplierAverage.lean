/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Calculus.Deriv.Shift
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierAverage

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval ContDiff
open Real

theorem circle_mem_disk {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    circleMap 0 t θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_circleMap_zero, abs_lt]
  exact ht

theorem joint_contDiff {F : ℂ → ℂ} {n : ℕ∞ω} (hF : ContDiffOn ℝ n F (ball 0 1)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2))
      (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  refine hF.comp ?_ (fun p hp => circle_mem_disk hp.1 p.2)
  apply ContDiff.contDiffOn
  have h₁ : ContDiff ℝ n (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ n (fun p : ℝ × ℝ => circleMap 0 1 p.2) :=
    (contDiff_circleMap 0 1).comp contDiff_snd
  simp only [TauCeti.circleMap_zero_one] at h₂
  simpa only [circleMap_zero] using h₁.mul h₂

theorem circleAverage_interval (F : ℂ → ℂ) (t : ℝ) :
    circleAverage F 0 t = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 t θ) :=
  rfl

theorem circleAverage_contDiffOn_coe {F : ℂ → ℂ} {n : ENat}
    (hF : ContDiffOn ℝ (n : ℕ∞ω) F (ball 0 1)) :
    ContDiffOn ℝ (n : ℕ∞ω) (circleAverage F 0) (Ioo (-1) 1) := by
  have h := (convex_Ioo (-1 : ℝ) 1).contDiffOn_setIntegral_of_contDiffOn
    (ν := volume) (n := n) isOpen_Ioo.uniqueDiffOn (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn
    (joint_contDiff hF) (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    isCompact_Icc.measure_ne_top (prod_mono Subset.rfl (subset_univ _))
  refine ((contDiffOn_const (c := (2 * π)⁻¹)).smul h).congr ?_
  intro x _
  change circleAverage F 0 x = (2 * π)⁻¹ • ∫ θ in Icc 0 (2 * π), F (circleMap 0 x θ)
  rw [circleAverage_interval, intervalIntegral.integral_of_le
    (by positivity : (0 : ℝ) ≤ 2 * π), ← integral_Icc_eq_integral_Ioc]

theorem circleAverage_contDiffOn {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1)) :
    ContDiffOn ℝ 2 (circleAverage F 0) (Ioo (-1) 1) :=
  circleAverage_contDiffOn_coe (n := 2) hF

theorem circleAverage_deriv {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    deriv (circleAverage F 0) t =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s => F (circleMap 0 s θ)) t := by
  have hJ := joint_contDiff hF
  have hopen : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hC (θ : ℝ) (_ : θ ∈ uIcc 0 (2 * π)) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => F (circleMap 0 p.1 p.2)) (t, θ) :=
    (hJ.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ _⟩)).of_le (by norm_num)
  have hd (θ : ℝ) (hθ : θ ∈ uIcc 0 (2 * π)) :
      HasDerivAt (fun s => F (circleMap 0 s θ)) (deriv (fun s => F (circleMap 0 s θ)) t) t := by
    have hpath : ContDiffAt ℝ 1 (fun s : ℝ => (s, θ)) t :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (((hC θ hθ).comp t hpath).differentiableAt one_ne_zero).hasDerivAt
  have h := TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt hC hd
  have he : circleAverage F 0 =
      fun s => (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 s θ) :=
    funext (circleAverage_interval F)
  rw [he]
  exact (h.const_smul ((2 * π)⁻¹ : ℝ)).deriv

theorem circleAverage_deriv₂ {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F (ball 0 1))
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    deriv (deriv (circleAverage F 0)) t =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), deriv (deriv fun s => F (circleMap 0 s θ)) t := by
  obtain ⟨_, h⟩ := TauCeti.hasDerivAt_deriv_intervalIntegral_of_contDiffOn
    (isOpen_Ioo.prod isOpen_univ) (joint_contDiff hF)
    (x₀ := t) (a := 0) (b := 2 * π)
    (fun p hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ ht, mem_univ _⟩)
  have hEq : deriv (circleAverage F 0) =ᶠ[𝓝 t]
      fun s => (2 * π)⁻¹ • deriv (fun a => ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 a θ)) s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hh := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioo.prod isOpen_univ)
      ((joint_contDiff hF).of_le (by norm_num)) (x₀ := s) (a := 0) (b := 2 * π)
      (fun p hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ hs, mem_univ _⟩)
    have he : circleAverage F 0 =
        fun a => (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 a θ) :=
      funext (circleAverage_interval F)
    rw [he]
    exact (hh.2.const_smul ((2 * π)⁻¹ : ℝ)).deriv.trans (by rw [hh.2.deriv])
  exact ((h.const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq hEq).deriv

theorem circleAverage_deriv_zero (F : ℂ → ℂ) :
    deriv (circleAverage F 0) 0 = 0 := by
  have he : (fun t : ℝ => circleAverage F 0 (-t)) = circleAverage F 0 :=
    funext fun _ => circleAverage_neg_radius
  have h := (deriv_comp_neg (f := circleAverage F 0) (x := (0 : ℝ)))
  rw [he, neg_zero] at h
  exact CharZero.neg_eq_self_iff.mp h.symm

end Bolza.SpectralTrace.EigenfunctionMultiplierAverage

#print axioms Bolza.SpectralTrace.EigenfunctionMultiplierAverage.circleAverage_contDiffOn_coe
