/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaModeDomainBase
import Bolza.SpectralTrace.SigmaModeRowsL2
import Bolza.SpectralTrace.AbelHalfTestRowEnergy

/-! Pairing and energy identities for the triangular rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeDomainRows

open MeasureTheory
open scoped UpperHalfPlane Matrix InnerProductSpace ComplexConjugate BigOperators
open SigmaModeDomainBase
open SigmaModeRowsBase (testHeight testRadius)
open SigmaModeRowsL2 (norm_sq_eq_integral_of_ae)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ) (hF : MeasurableSet F)
  (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B)

variable {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)

include hc hR in
private theorem integrable_kernel_action_component (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (v : DomainL2 F ι) (i : ι) :
    Integrable (fun w => (halfKernelAt c R χ z w *ᵥ WithLp.ofLp (v w)) i) (volume.restrict F) := by
  simp only [Matrix.mulVec, dotProduct]
  apply integrable_finsetSum
  intro j _
  exact (memLp_kernel_entryAt χ F hc hR hF o B hbounded z i j).integrable_mul ((Lp.memLp v).eval_piLp j)

/-- Pairing with the row gives the conjugate of the integrated action component. -/
theorem inner_kernelRowAt (z : ℍ) (v : DomainL2 F ι) (i : ι) :
    inner ℂ v (kernelRowAt χ F hc hR hF o B hbounded z i) =
      conj ((∫ w in F, halfKernelAt c R χ z w *ᵥ WithLp.ofLp (v w)) i) := by
  rw [L2.inner_def, eval_integral (integrable_kernel_action_component χ F hc hR hF o B hbounded z v) i,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [kernelRowAt_ae χ F hc hR hF o B hbounded z i] with w hw
  rw [hw]
  simp only [PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    map_sum, map_mul] <;> rfl

private theorem norm_sq_row (z : ℍ) (i : ι) :
    ‖kernelRowAt χ F hc hR hF o B hbounded z i‖ ^ 2 = ∫ w in F, ∑ j, ‖halfKernelAt c R χ z w i j‖ ^ 2 := by
  simpa only [PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ), PiLp.toLp_apply, RCLike.norm_conj]
    using norm_sq_eq_integral_of_ae _ _ (kernelRowAt_ae χ F hc hR hF o B hbounded z i)

include hc hR in
private theorem integrable_entry_sum (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (i : ι) :
    Integrable (fun w => ∑ j, ‖halfKernelAt c R χ z w i j‖ ^ 2) (volume.restrict F) :=
  integrable_finsetSum _ fun j _ => by
    have h := memLp_kernel_entryAt χ F hc hR hF o B hbounded z i j
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem kernelRowAt_norm_sq (z : ℍ) :
    (∑ i, ‖kernelRowAt χ F hc hR hF o B hbounded z i‖ ^ 2) =
      ∫ w in F, ∑ i, ∑ j, ‖halfKernelAt c R χ z w i j‖ ^ 2 := by
  calc
    _ = ∑ i, ∫ w in F, ∑ j, ‖halfKernelAt c R χ z w i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => norm_sq_row χ F hF o B hbounded hc hR z i
    _ = _ := (integral_finsetSum _ (fun i _ => integrable_entry_sum χ F hc hR hF o B hbounded z i)).symm

theorem kernelRowAt_integrable :
    Integrable (fun z => ∑ i, ‖kernelRowAt χ F hc hR hF o B hbounded z i‖ ^ 2) (volume.restrict F) := by
  simp_rw [kernelRowAt_norm_sq]
  exact AbelHalfTestRowEnergy.integrableOn_matrix_row_energy χ hc hR F hF o B hbounded

theorem inner_kernelRow (z : ℍ) (v : DomainL2 F ι) (i : ι) :
    inner ℂ v (kernelRow χ F hF o B hbounded z i) =
      conj ((∫ w in F, halfKernel χ z w *ᵥ WithLp.ofLp (v w)) i) :=
  inner_kernelRowAt χ F hF o B hbounded (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) z v i

theorem kernelRow_norm_sq (z : ℍ) :
    (∑ i, ‖kernelRow χ F hF o B hbounded z i‖ ^ 2) =
      ∫ w in F, ∑ i, ∑ j, ‖halfKernel χ z w i j‖ ^ 2 :=
  kernelRowAt_norm_sq χ F hF o B hbounded (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) z

theorem kernelRow_integrable :
    Integrable (fun z => ∑ i, ‖kernelRow χ F hF o B hbounded z i‖ ^ 2) (volume.restrict F) :=
  kernelRowAt_integrable χ F hF o B hbounded (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius])

#print axioms kernelRowAt_integrable

end Bolza.SpectralTrace.SigmaModeDomainRows
