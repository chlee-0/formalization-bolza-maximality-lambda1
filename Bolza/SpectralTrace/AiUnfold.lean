/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.TwistedKernelCovariance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
A finite first stage of geometric unfolding. Use one list of group elements
over a bounded fundamental region. Group the resulting integrals by the
actual conjugacy class. The centralizer-domain change of variables stays open.
The support assumption concerns the RADIAL KERNEL in distance, not the
Fourier test. Transferring the cutoff through the Abel inverse is separate.
-/
noncomputable section
set_option autoImplicit false
namespace Bolza.SpectralTrace.AiUnfold

open MeasureTheory TwistedKernel
open scoped BigOperators
variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [Fintype ι] [DecidableEq ι]

theorem finite_window [IsIsometricSMul Γ X] [ProperSpace X]
    [ProperlyDiscontinuousSMul Γ X] (F : Set X) (o : X) (R : ℝ)
    (hF : ∀ z ∈ F, dist o z ≤ R) (k : ℝ → ℂ) (hk : HasCompactSupport k) :
    ∃ s : Finset Γ, ∀ z ∈ F, ∀ w ∈ F, ∀ γ : Γ, k (dist z (γ • w)) ≠ 0 → γ ∈ s := by
  classical
  obtain ⟨D, hD⟩ := hk.isCompact.bddAbove
  have hfinite := finite_motions (Γ := Γ) o o (R + D + R)
  refine ⟨hfinite.toFinset, ?_⟩
  intro z hz w hw γ h
  apply hfinite.mem_toFinset.mpr
  change dist o (γ • o) ≤ R + D + R
  have hd : dist z (γ • w) ≤ D := hD (subset_tsupport k h)
  have hw' : dist (γ • w) (γ • o) ≤ R := by rw [dist_smul, dist_comm]; exact hF _ hw
  linarith only [dist_triangle o z (γ • w), dist_triangle o (γ • w) (γ • o),
    hF z hz, hd, hw']

theorem trace_on_window (χ : Γ →* Matrix.unitaryGroup ι ℂ) (k : ℝ → ℂ)
    {s : Finset Γ} {z : X} (hs : ∀ γ : Γ, k (dist z (γ • z)) ≠ 0 → γ ∈ s) :
    Matrix.trace (kernel χ k z z) =
      ∑ γ ∈ s, k (dist z (γ • z)) * Matrix.trace (χ γ).val := by
  have hsub : Function.support (summand χ k z z) ⊆ (s : Set Γ) := by
    intro γ hγ
    exact hs γ (fun he => hγ (by simp only [summand, he, zero_smul]))
  rw [kernel, finsum_eq_sum_of_support_subset _ hsub, Matrix.trace_sum]
  simp only [summand, Matrix.trace_smul, smul_eq_mul]

/-- Integrate first, then sort the finite integrals by conjugacy class.
No assumption that the stabilizers act freely at the cone points. -/
theorem geometric_classes [MeasurableSpace X] {κ : Type*} [DecidableEq κ]
    (μ : Measure X) (F : Set X) (hF : MeasurableSet F)
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (k : ℝ → ℂ)
    (s : Finset Γ) (tag : Γ → κ)
    (hs : ∀ z ∈ F, ∀ γ : Γ, k (dist z (γ • z)) ≠ 0 → γ ∈ s)
    (hi : ∀ γ ∈ s, IntegrableOn (fun z => k (dist z (γ • z))) F μ) :
    (∫ z in F, Matrix.trace (kernel χ k z z) ∂μ) =
      ∑ c ∈ s.image tag, ∑ γ ∈ s with tag γ = c,
        (∫ z in F, k (dist z (γ • z)) ∂μ) * Matrix.trace (χ γ).val := by
  let g (γ : Γ) (z : X) := k (dist z (γ • z)) * Matrix.trace (χ γ).val
  have hg : ∀ γ ∈ s, Integrable (g γ) (μ.restrict F) := by
    intro γ hγ
    have hx : Integrable (fun z => k (dist z (γ • z))) (μ.restrict F) := hi γ hγ
    exact hx.mul_const _
  calc
    _ = ∫ z in F, ∑ γ ∈ s, g γ z ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hF] with z hz
      exact trace_on_window χ k (hs z hz)
    _ = ∑ γ ∈ s, (∫ z in F, k (dist z (γ • z)) ∂μ) * Matrix.trace (χ γ).val := by
      rw [integral_finsetSum _ hg]
      exact Finset.sum_congr rfl fun γ _ => by simp only [g, integral_mul_const]
    _ = _ := (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image tag) (g := tag) (fun _ h => Finset.mem_image_of_mem tag h)
      (fun γ => (∫ z in F, k (dist z (γ • z)) ∂μ) * Matrix.trace (χ γ).val)).symm

end Bolza.SpectralTrace.AiUnfold

#check Bolza.SpectralTrace.AiUnfold.finite_window
#print axioms Bolza.SpectralTrace.AiUnfold.finite_window
#check Bolza.SpectralTrace.AiUnfold.trace_on_window
#print axioms Bolza.SpectralTrace.AiUnfold.trace_on_window
#check Bolza.SpectralTrace.AiUnfold.geometric_classes
#print axioms Bolza.SpectralTrace.AiUnfold.geometric_classes
