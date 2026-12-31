/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.KernelActionDomainMotions
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Integrability and unfolding for a supported scalar periodization. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionDomainCell

open Function MeasureTheory Metric Set
open scoped BigOperators
open KernelActionDomainMotions (exists_cell_window)

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [MulAction Γ X]
  [ProperlyDiscontinuousSMul Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {μ : Measure X} [SMulInvariantMeasure Γ X μ]

private theorem periodization_eq_sum {w z : X} {R : ℝ} {h : X → ℂ}
    (hsupp : support h ⊆ closedBall z R) {s : Finset Γ}
    (hs : ∀ γ ∉ s, γ • w ∉ closedBall z R) :
    (∑ᶠ γ : Γ, h (γ • w)) = ∑ γ ∈ s, h (γ • w) := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro γ hγ
  by_contra hout
  exact hs γ hout (hsupp hγ)

/-- The compactly supported scalar periodization is integrable on the cell. -/
theorem integrableOn_periodization (F : Set X) (hF : MeasurableSet F) (o : X) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : X) (R : ℝ)
    {h : X → ℂ} (hh : Integrable h μ) (hsupp : support h ⊆ closedBall z R) :
    IntegrableOn (fun w => ∑ᶠ γ : Γ, h (γ • w)) F μ := by
  classical
  obtain ⟨s, hs⟩ := exists_cell_window (Γ := Γ) F o B hbounded z R
  have hsum : Integrable (fun w : X => ∑ γ ∈ s, h (γ • w)) (μ.restrict F) :=
    integrable_finsetSum s (fun γ _ =>
      ((measurePreserving_smul γ μ).integrable_comp_of_integrable hh).integrableOn)
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem (μ := μ) hF] with w hw
  exact (periodization_eq_sum hsupp (hs w hw)).symm

/-- The integral over the cell unfolds to the whole space. -/
theorem cell_unfold [Countable Γ] (F : Set X) (hF : MeasurableSet F)
    (hfund : IsFundamentalDomain Γ F μ) (o : X) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : X) (R : ℝ)
    {h : X → ℂ} (hh : Integrable h μ) (hsupp : support h ⊆ closedBall z R) :
    (∫ w in F, ∑ᶠ γ : Γ, h (γ • w) ∂μ) = ∫ w, h w ∂μ := by
  classical
  obtain ⟨s, hs⟩ := exists_cell_window (Γ := Γ) F o B hbounded z R
  have hout (γ : Γ) (hγ : γ ∉ s) : (∫ w in F, h (γ • w) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := μ) hF] with w hw
    change h (γ • w) = 0
    by_contra hne
    exact hs w hw γ hγ (hsupp hne)
  calc
    _ = ∫ w in F, ∑ γ ∈ s, h (γ • w) ∂μ := by
      apply setIntegral_congr_fun hF
      intro w hw
      exact periodization_eq_sum hsupp (hs w hw)
    _ = ∑ γ ∈ s, ∫ w in F, h (γ • w) ∂μ :=
      integral_finsetSum s (fun γ _ =>
        ((measurePreserving_smul γ μ).integrable_comp_of_integrable hh).integrableOn)
    _ = ∫ w, h w ∂μ := by rw [hfund.integral_eq_tsum'' h hh, tsum_eq_sum hout]

end Bolza.SpectralTrace.KernelActionDomainCell
