/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialVertexLoad
import Bolza.KYBall.TrialVertexPolar

/-! Fill a puncture in the conformal-coordinate weak equation at a trial vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinVertexWeakExtension

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open EuclideanRadialPair (pairing)
open TrialVertexPolar (vertexCutoff vertexCutoff_smooth tendsto_vertex_pairing_on_ball)
open TrialVertexLoad (tendsto_punctured_load)
open WeakRadialCutoff (cutoff)

variable {r : ℝ}

local notation "U" => ball (0 : ℂ) r
local notation "μ" => Measure.restrict (volume : Measure ℂ) U

private theorem cutoff_radius (ε : ℝ) (p : ℂ) : vertexCutoff ε p = cutoff ε ε ‖p‖ := by
  change cutoff ε ε (Real.sqrt (Complex.normSq p)) = cutoff ε ε ‖p‖
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg p)]

private theorem continuous_pairing {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : Continuous (pairing f g) := by
  unfold pairing
  have hF := hf.continuous_fderiv one_ne_zero
  have hG := hg.continuous_fderiv one_ne_zero
  exact ((hF.clm_apply continuous_const).mul (hG.clm_apply continuous_const)).add
    ((hF.clm_apply continuous_const).mul (hG.clm_apply continuous_const))

private theorem pairing_cutoff {f η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) {ε : ℝ} (hε : 0 < ε)
    (p : ℂ) :
    pairing f (fun w => η w * (1 - vertexCutoff ε w)) p =
      pairing f η p * (1 - vertexCutoff ε p) - η p * pairing f (vertexCutoff ε) p := by
  have hη' := (hη.differentiable (by simp)) p
  have hcut := ((vertexCutoff_smooth hε).differentiable (by simp)) p
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub hcut.hasFDerivAt
  have hm := (hη'.hasFDerivAt.fun_mul hsub).fderiv
  simp only [Pi.sub_apply] at hm
  unfold pairing
  rw [hm]
  simp only [IsAddApply.add_apply, IsSubApply.sub_apply,
    IsZeroApply.zero_apply, IsSMulApply.smul_apply, smul_eq_mul]
  ring

/-- Weak equations for smooth tests supported away from a vertex imply the
same equation for the original test. The scalar load is the one in the
Euclidean chart, with any native volume factor absorbed into it. -/
theorem weak_on_ball_of_punctured (hr : 0 < r) (f η load : ℂ → ℝ)
    (hf : ContDiff ℝ 1 f) (hη : ContDiff ℝ ∞ η)
    (hL : IntegrableOn (fun p => load p * η p) U)
    (hweak : ∀ t : ℂ → ℝ, ContDiff ℝ ∞ t →
      t =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) → tsupport t ⊆ tsupport η →
      (∫ p in U, pairing f t p) = ∫ p in U, load p * t p) :
    (∫ p in U, pairing f η p) = ∫ p in U, load p * η p := by
  have hne : ∀ᵐ x ∂(volume : Measure ℂ), x ≠ 0 := by
    rw [ae_iff]
    rw [show {p : ℂ | ¬ p ≠ 0} = {(0 : ℂ)} by ext p; simp]
    exact measure_singleton (0 : ℂ)
  have hNorm : ∀ᵐ x ∂μ, 0 < ‖x‖ := (ae_restrict_of_ae hne).mono fun _ hx =>
    norm_pos_iff.mpr hx
  have hp := continuous_pairing hf (hη.of_le (by simp))
  have hint {g : ℂ → ℝ} (hg : Continuous g) : IntegrableOn g U :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
      ball_subset_closedBall
  have hl := tendsto_punctured_load μ norm _ continuous_norm.measurable hNorm hL
  have hpair := tendsto_punctured_load μ norm _ continuous_norm.measurable hNorm (hint hp)
  have hflux := tendsto_vertex_pairing_on_ball hr hf hη.continuous
  have hleft : Tendsto (fun ε : ℝ =>
      (∫ p in U, pairing f η p * (1 - cutoff ε ε ‖p‖)) -
        ∫ p in U, η p * pairing f (vertexCutoff ε) p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p in U, pairing f η p)) := by
    simpa only [sub_zero] using hpair.sub hflux
  apply tendsto_nhds_unique_of_eventuallyEq hleft hl
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have he : 0 < ε := hε
  let t (p : ℂ) : ℝ := η p * (1 - vertexCutoff ε p)
  have ht : ContDiff ℝ ∞ t := hη.mul (contDiff_const.sub (vertexCutoff_smooth he))
  have hzero : t =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := by
    have hnc : ContinuousAt (fun p : ℂ => ‖p‖) 0 := continuous_norm.continuousAt
    filter_upwards [hnc.eventually_lt continuousAt_const
      (show ‖(0 : ℂ)‖ < ε by simpa using he)] with p hp'
    simp [t, cutoff_radius, WeakRadialCutoff.cutoff_of_le he hp'.le]
  have hs : tsupport t ⊆ tsupport η := by
    apply closure_mono
    intro p hp
    change t p ≠ 0 at hp
    change η p ≠ 0
    intro h
    exact hp (by simp [t, h])
  have hc := (vertexCutoff_smooth he).continuous
  have h₁ : IntegrableOn (fun p => pairing f η p * (1 - vertexCutoff ε p)) U :=
    hint (hp.mul (continuous_const.sub hc))
  have h₂ : IntegrableOn (fun p => η p * pairing f (vertexCutoff ε) p) U :=
    hint (hη.continuous.mul (continuous_pairing hf
      ((vertexCutoff_smooth he).of_le (by simp))))
  have hpairT : pairing f t = fun p =>
      pairing f η p * (1 - vertexCutoff ε p) - η p * pairing f (vertexCutoff ε) p :=
    funext (pairing_cutoff hη he)
  have hEq := hweak t ht hzero hs
  rw [hpairT, integral_sub h₁ h₂] at hEq
  simpa only [t, ← mul_assoc, cutoff_radius] using hEq

/-- The unit-ball weak equation after filling the puncture. -/
theorem weak_at_vertex_of_punctured (f η load : ℂ → ℝ)
    (hf : ContDiff ℝ 1 f) (hη : ContDiff ℝ ∞ η)
    (hL : IntegrableOn (fun p => load p * η p) (ball (0 : ℂ) 1))
    (hweak : ∀ t : ℂ → ℝ, ContDiff ℝ ∞ t →
      t =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) → tsupport t ⊆ tsupport η →
      (∫ p in ball (0 : ℂ) 1, pairing f t p) = ∫ p in ball (0 : ℂ) 1, load p * t p) :
    (∫ p in ball (0 : ℂ) 1, pairing f η p) = ∫ p in ball (0 : ℂ) 1, load p * η p :=
  weak_on_ball_of_punctured zero_lt_one f η load hf hη hL hweak

end Bolza.KYBall.KleinVertexWeakExtension

#print axioms Bolza.KYBall.KleinVertexWeakExtension.weak_at_vertex_of_punctured
#print axioms Bolza.KYBall.KleinVertexWeakExtension.weak_on_ball_of_punctured
