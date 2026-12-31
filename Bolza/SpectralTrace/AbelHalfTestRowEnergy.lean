/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestCentreL2
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint integrability of the squared native kernel on the common finite window. -/

noncomputable section

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace Bolza.SpectralTrace.AbelHalfTestRowEnergy

open AbelDistanceSupport (distanceProfile)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open TwistedKernel (kernel summand)

set_option maxHeartbeats 1500000 in
/-- Each entry of the actual bounded-region kernel lies in L² on the product of its two native
area measures. Stabilizers are counted by the same finite group window. -/
theorem memLp_kernel_entry_product {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    [MulAction Γ ℍ] [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ]
    [SMulInvariantMeasure Γ ℍ volume]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (i j : ι) :
    MemLp (fun p : ℍ × ℍ => kernel χ (distanceProfile (triangular c R)) p.1 p.2 i j) 2
      ((volume.restrict F).prod (volume.restrict F)) := by
  classical
  let μ : Measure ℍ := volume.restrict F
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_closedBall o B).measure_ne_top
      (measure_mono fun w hw => mem_closedBall.mpr (by rw [dist_comm]; exact hbounded w hw)))
  let k := distanceProfile (triangular c R)
  obtain ⟨s, hs⟩ := AbelDistanceSupport.distanceProfile_finite_window (Γ := Γ)
    F o B hbounded hR.le (fun _ h => triangular_eq_zero (c := c) h)
  have hk : Measurable k := AbelHalfTestUpperL2.measurable_profile (c := c) hR.le
  let M := ∫ w : ℍ, ‖k (dist w UpperHalfPlane.I)‖ ^ 2
  have hscalar (γ : Γ) : MemLp (fun p : ℍ × ℍ => k (dist p.1 (γ • p.2))) 2
      (μ.prod μ) := by
    have hγ : MeasurePreserving (fun w : ℍ => γ • w) volume volume :=
      measurePreserving_smul γ volume
    have hdist : Measurable (fun p : ℍ × ℍ => dist p.1 (γ • p.2)) :=
      measurable_fst.dist (hγ.measurable.comp measurable_snd)
    have hm := hk.comp hdist
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    have hsq := hm.norm.pow_const 2
    apply (integrable_prod_iff hsq.aestronglyMeasurable).mpr
    have hslice (z : ℍ) : Integrable (fun w : ℍ => ‖k (dist z (γ • w))‖ ^ 2) volume := by
      have hz := AbelHalfTestCentreL2.memLp_at hc hR z
      exact hγ.integrable_comp_of_integrable ((memLp_two_iff_integrable_sq_norm
        hz.aestronglyMeasurable).mp hz)
    refine ⟨Filter.Eventually.of_forall fun z => (hslice z).mono_measure Measure.restrict_le_self, ?_⟩
    refine (integrable_const M : Integrable (fun _ : ℍ => M) μ).mono'
      hsq.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards with z
    change ‖∫ w : ℍ, ‖‖k (dist z (γ • w))‖ ^ 2‖ ∂μ‖ ≤ M
    have hnorm (w : ℍ) : ‖‖k (dist z (γ • w))‖ ^ 2‖ = ‖k (dist z (γ • w))‖ ^ 2 :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hnorm]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫ w : ℍ, ‖k (dist z (γ • w))‖ ^ 2 :=
        integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hslice z)
      _ = M := (hγ.integral_comp (IsometryEquiv.constSMul (X := ℍ) γ).toHomeomorph.measurableEmbedding
        (fun w : ℍ => ‖k (dist z w)‖ ^ 2)).trans
          (AbelHalfTestCentreL2.integral_at (hk.norm.pow_const 2) z)
  have hterm (γ : Γ) : MemLp (fun p : ℍ × ℍ => (summand χ k p.1 p.2 γ) i j) 2 (μ.prod μ) :=
    (hscalar γ).mul_const ((χ γ).val i j)
  have hsum : MemLp (fun p : ℍ × ℍ => ∑ γ ∈ s, (summand χ k p.1 p.2 γ) i j) 2 (μ.prod μ) :=
    memLp_finsetSum s (fun γ _ => hterm γ)
  refine MemLp.ae_eq ?_ hsum
  have hregion : ∀ᵐ p : ℍ × ℍ ∂μ.prod μ, p.1 ∈ F ∧ p.2 ∈ F := by
    have hr : MeasurableSet {p : ℍ × ℍ | p.1 ∈ F ∧ p.2 ∈ F} :=
      (hF.preimage measurable_fst).inter (hF.preimage measurable_snd)
    apply (Measure.ae_prod_iff_ae_ae hr).2
    filter_upwards [ae_restrict_mem (μ := volume) hF] with z hz
    filter_upwards [ae_restrict_mem (μ := volume) hF] with w hw
    exact ⟨hz, hw⟩
  filter_upwards [hregion] with p hp
  have hsub : Function.support (summand χ k p.1 p.2) ⊆ (s : Set Γ) := by
    intro γ hγ
    apply hs p.1 hp.1 p.2 hp.2 γ
    intro he
    apply hγ
    change k (dist p.1 (γ • p.2)) • (χ γ).val = 0
    change k (dist p.1 (γ • p.2)) = 0 at he
    rw [he, zero_smul]
  have he := congrArg (fun A : Matrix ι ι ℂ => A i j) (finsum_eq_sum_of_support_subset _ hsub)
  simpa only [kernel, Matrix.sum_apply] using he.symm

/-- The sum of squared matrix entries, which equals the sum of squared
Hermitian row norms under the finite-fibre identification, has finite
outer row energy. -/
theorem integrableOn_matrix_row_energy {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    [MulAction Γ ℍ] [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ]
    [SMulInvariantMeasure Γ ℍ volume]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) :
    IntegrableOn (fun z : ℍ => ∫ w in F, ∑ i : ι, ∑ j : ι,
      ‖kernel χ (distanceProfile (triangular c R)) z w i j‖ ^ 2) F := by
  let K : ℍ × ℍ → Matrix ι ι ℂ :=
    fun p => kernel χ (distanceProfile (triangular c R)) p.1 p.2
  let μ : Measure ℍ := volume.restrict F
  have hentry (i j : ι) : Integrable (fun p => ‖K p i j‖ ^ 2) (μ.prod μ) := by
    have hk := memLp_kernel_entry_product χ hc hR F hF o B hbounded i j
    exact (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have hall : Integrable (fun p => ∑ i : ι, ∑ j : ι, ‖K p i j‖ ^ 2) (μ.prod μ) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hentry i j))
  exact hall.integral_prod_left

end Bolza.SpectralTrace.AbelHalfTestRowEnergy

#print axioms Bolza.SpectralTrace.AbelHalfTestRowEnergy.memLp_kernel_entry_product
#print axioms Bolza.SpectralTrace.AbelHalfTestRowEnergy.integrableOn_matrix_row_energy
