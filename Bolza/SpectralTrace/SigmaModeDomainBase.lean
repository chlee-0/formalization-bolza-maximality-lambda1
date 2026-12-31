/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestCentreL2
import Bolza.SpectralTrace.KernelActionDomainMotions
import Bolza.SpectralTrace.SigmaModeRowsBase

/-! Conjugated triangular kernel rows on a bounded measurable region. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeDomainBase

open MeasureTheory Metric
open scoped UpperHalfPlane ComplexConjugate
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open SigmaModeRowsBase (testHeight testRadius)
open TwistedKernel (kernel summand)

abbrev DomainL2 (F : Set ℍ) (ι : Type*) [Fintype ι] :=
  Lp (EuclideanSpace ℂ ι) 2 (volume.restrict F)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]

/-- The kernel of the unsquared triangular test. -/
abbrev halfKernelAt (c R : ℝ) (χ : Γ →* Matrix.unitaryGroup ι ℂ) (z w : ℍ) : Matrix ι ι ℂ :=
  kernel χ (distanceProfile (triangular c R)) z w

/-- The original triangular test at scale `3/10`. -/
abbrev halfKernel (χ : Γ →* Matrix.unitaryGroup ι ℂ) (z w : ℍ) : Matrix ι ι ℂ :=
  halfKernelAt testHeight testRadius χ z w

variable [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ]
  [SMulInvariantMeasure Γ ℍ volume] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ)

variable {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)

include hc hR in
private theorem memLp_summand_entry (z : ℍ) (i j : ι) (γ : Γ) :
    MemLp (fun w : ℍ =>
      summand χ (distanceProfile (triangular c R)) z w γ i j)
      2 (volume.restrict F) := by
  let k := distanceProfile (triangular c R)
  have hr : MemLp (fun w : ℍ => k (dist z (γ • w))) 2 volume :=
    (AbelHalfTestCentreL2.memLp_at hc hR z).comp_measurePreserving (measurePreserving_smul γ volume)
  exact (hr.mul_const ((χ γ).val i j)).mono_measure Measure.restrict_le_self

include hc hR in
/-- Every fixed-centre entry is square integrable on the bounded region. -/
theorem memLp_kernel_entryAt (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i j : ι) :
    MemLp (fun w => halfKernelAt c R χ z w i j) 2 (volume.restrict F) := by
  classical
  let k := distanceProfile (triangular c R)
  obtain ⟨s, hs⟩ := KernelActionDomainMotions.exists_cell_window (Γ := Γ) F o B hbounded z R
  refine MemLp.ae_eq ?_ (memLp_finsetSum s (fun γ _ => memLp_summand_entry χ F hc hR z i j γ))
  filter_upwards [ae_restrict_mem (μ := volume) hF] with w hw
  have hsub : Function.support (summand χ k z w) ⊆ (s : Set Γ) := by
    intro γ hγ
    by_contra hout
    have hdist : ¬ dist (γ • w) z ≤ R :=
      fun h => hs w hw γ hout (mem_closedBall.mpr h)
    have hcut : R ≤ |dist z (γ • w)| := by
      rw [abs_of_nonneg dist_nonneg, dist_comm]
      exact (lt_of_not_ge hdist).le
    have hk : k (dist z (γ • w)) = 0 :=
      distanceProfile_eq_zero (g := triangular c R)
        hR.le (fun _ ht => triangular_eq_zero ht) hcut
    exact hγ (by rw [summand, hk, zero_smul])
  have he := congrArg (fun A : Matrix ι ι ℂ => A i j) (finsum_eq_sum_of_support_subset _ hsub)
  simpa only [halfKernelAt, k, kernel, Matrix.sum_apply] using he.symm

include hc hR in
private theorem memLp_rowAt (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) :
    MemLp (fun w => (WithLp.toLp 2 (fun j => conj (halfKernelAt c R χ z w i j)) :
      EuclideanSpace ℂ ι)) 2 (volume.restrict F) := by
  apply MemLp.of_eval_piLp
  intro j
  exact (memLp_kernel_entryAt χ F hc hR hF o B hbounded z i j).star

/-- Riesz row for the matrix action, using the conjugate-linear first slot. -/
def kernelRowAt (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) : DomainL2 F ι :=
  (memLp_rowAt χ F hc hR hF o B hbounded z i).toLp _

theorem kernelRowAt_ae (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) :
    (kernelRowAt χ F hc hR hF o B hbounded z i : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (fun j => conj (halfKernelAt c R χ z w i j)) :=
  (memLp_rowAt χ F hc hR hF o B hbounded z i).coeFn_toLp

theorem memLp_kernel_entry (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i j : ι) :
    MemLp (fun w => halfKernel χ z w i j) 2 (volume.restrict F) :=
  memLp_kernel_entryAt χ F (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius])
    hF o B hbounded z i j

def kernelRow (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) : DomainL2 F ι :=
  kernelRowAt χ F (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) hF o B hbounded z i

theorem kernelRow_ae (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) :
    (kernelRow χ F hF o B hbounded z i : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (fun j => conj (halfKernel χ z w i j)) :=
  kernelRowAt_ae χ F (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) hF o B hbounded z i

#print axioms memLp_kernel_entryAt
#print axioms kernelRowAt_ae

end Bolza.SpectralTrace.SigmaModeDomainBase
