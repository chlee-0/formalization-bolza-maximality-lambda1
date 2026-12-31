/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestCentreL2
import Bolza.SpectralTrace.KernelActionUnfoldMotions
import Bolza.SpectralTrace.NativeDeckVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The conjugated rows of the triangular kernel on the native Dirichlet cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeRowsBase

open MeasureTheory Metric
open scoped UpperHalfPlane ComplexConjugate
open ThinPartAmbientCharts (action)
open ThinPartNativeDirichlet (cell cell_closed)
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open TwistedKernel (kernel summand)

abbrev testHeight : ℝ := 1 / (4 * (3 / 10 : ℝ) ^ 2)
abbrev testRadius : ℝ := 2 * (3 / 10 : ℝ)

abbrev cellMeasure (G : WPNativeBolzaEvaluation.Geometry) (x : ℍ) : Measure ℍ :=
  volume.restrict (cell G.group x)

abbrev CellL2 (G : WPNativeBolzaEvaluation.Geometry) (x : ℍ) (ι : Type*) [Fintype ι] :=
  Lp (EuclideanSpace ℂ ι) 2 (cellMeasure G x)

variable (G : WPNativeBolzaEvaluation.Geometry) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (χ : G.group →* Matrix.unitaryGroup ι ℂ)

/-- The kernel of the unsquared triangular test, with the native deck action. -/
def halfKernel (z w : ℍ) : Matrix ι ι ℂ :=
  letI := action G.group
  kernel χ (distanceProfile (triangular testHeight testRadius)) z w

set_option profiler true in
private theorem memLp_summand_entry (x z : ℍ) (i j : ι) (γ : G.group) :
    letI := action G.group
    MemLp (fun w : ℍ =>
      summand χ (distanceProfile (triangular testHeight testRadius)) z w γ i j)
      2 (cellMeasure G x) := by
  letI := action G.group
  let k := distanceProfile (triangular testHeight testRadius)
  have hc : 0 ≤ testHeight := by norm_num [testHeight]
  have hR : 0 < testRadius := by norm_num [testRadius]
  have hγ : MeasurePreserving (fun w : ℍ => γ • w) volume volume :=
    NativeDeckVolume.measurePreserving G.group G.disjoint G.analytic γ
  have hr : MemLp (fun w : ℍ => k (dist z (γ • w))) 2 volume :=
    (AbelHalfTestCentreL2.memLp_at hc hR z).comp_measurePreserving hγ
  exact (hr.mul_const ((χ γ).val i j)).mono_measure Measure.restrict_le_self

set_option profiler true in
/-- Each fixed-centre entry is in L², including at centres outside the cell.
The finite window bounds the number of summands. Each translated radial
profile is square-integrable on the plane. -/
theorem memLp_kernel_entry (x z : ℍ) (i j : ι) :
    MemLp (fun w => halfKernel G χ z w i j) 2 (cellMeasure G x) := by
  classical
  letI := action G.group
  let k := distanceProfile (triangular testHeight testRadius)
  have hR : 0 < testRadius := by norm_num [testRadius]
  obtain ⟨s, hs⟩ := KernelActionUnfoldMotions.exists_cell_window G x z testRadius
  refine MemLp.ae_eq ?_ (memLp_finsetSum s (fun γ _ => memLp_summand_entry G χ x z i j γ))
  filter_upwards [ae_restrict_mem (μ := volume) (cell_closed G.group x).measurableSet] with w hw
  have hsub : Function.support (summand χ k z w) ⊆ (s : Set G.group) := by
    intro γ hγ
    by_contra hout
    have hdist : ¬ dist (γ • w) z ≤ testRadius :=
      fun h => hs w hw γ hout (mem_closedBall.mpr h)
    have hcut : testRadius ≤ |dist z (γ • w)| := by
      rw [abs_of_nonneg dist_nonneg, dist_comm]
      exact (lt_of_not_ge hdist).le
    have hk : k (dist z (γ • w)) = 0 :=
      distanceProfile_eq_zero (g := triangular testHeight testRadius)
        hR.le (fun _ ht => triangular_eq_zero ht) hcut
    exact hγ (by rw [summand, hk, zero_smul])
  have he := congrArg (fun A : Matrix ι ι ℂ => A i j) (finsum_eq_sum_of_support_subset _ hsub)
  simpa only [halfKernel, k, kernel, Matrix.sum_apply] using he.symm

private theorem memLp_row (x z : ℍ) (i : ι) :
    MemLp (fun w => (WithLp.toLp 2 (fun j => conj (halfKernel G χ z w i j)) :
      EuclideanSpace ℂ ι)) 2 (cellMeasure G x) := by
  apply MemLp.of_eval_piLp
  intro j
  exact (memLp_kernel_entry G χ x z i j).star

/-- Riesz row for the matrix action, using the conjugate-linear first slot. -/
def kernelRow (x z : ℍ) (i : ι) : CellL2 G x ι :=
  (memLp_row G χ x z i).toLp _

theorem kernelRow_ae (x z : ℍ) (i : ι) :
    (kernelRow G χ x z i : ℍ → EuclideanSpace ℂ ι) =ᵐ[cellMeasure G x]
      fun w => WithLp.toLp 2 (fun j => conj (halfKernel G χ z w i j)) :=
  (memLp_row G χ x z i).coeFn_toLp

end Bolza.SpectralTrace.SigmaModeRowsBase
