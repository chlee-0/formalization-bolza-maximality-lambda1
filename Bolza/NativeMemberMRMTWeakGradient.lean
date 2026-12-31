/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberCoverBersChart
import RiemannDynamics.QC.LengthArea.Mollification

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberMRMTWeakGradient

open Complex Filter GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open NativeMemberCoverBers NativeMemberCoverBersChart
open scoped ENNReal

private theorem locallyIntegrable_of_memLpLocOn_two {g : ℂ → ℂ}
    (hg : RiemannDynamics.MemLpLocOn g 2 univ) : LocallyIntegrable g := by
  rw [locallyIntegrable_iff]
  intro k hk
  have : IsFiniteMeasure (volume.restrict k) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hmem : MemLp g 1 (volume.restrict k) :=
    (hg k (subset_univ _) hk).mono_exponent (by norm_num)
  exact memLp_one_iff_integrable.mp hmem

set_option maxHeartbeats 1000000 in
/-- The weak gradient of the selected normalized solution satisfies the
Beltrami equation with the literal native member coefficient. -/
theorem member_solution_weak_gradient (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let f := memberSolutionMap G x y hSB hsmall
    ∃ gx gy : ℂ → ℂ, RiemannDynamics.HasWeakGradient gx gy f univ ∧
      LocallyIntegrable gx ∧ LocallyIntegrable gy ∧
      ∀ᵐ z, (gx z + I * gy z) / 2 = memberCoefficient G x y hSB z * ((gx z - I * gy z) / 2) := by
  let f := memberSolutionMap G x y hSB hsmall
  obtain ⟨hOrientation, hSobolev, hBel⟩ := (member_solution_spec G x y hSB hsmall).1
  change RiemannDynamics.MemLpLocOn f 2 univ ∧
    (∃ gx gy : ℂ → ℂ, RiemannDynamics.HasWeakGradient gx gy f univ ∧
      RiemannDynamics.MemLpLocOn gx 2 univ ∧ RiemannDynamics.MemLpLocOn gy 2 univ)
    at hSobolev
  obtain ⟨gx, gy, hGrad, hgx, hgy⟩ := hSobolev.2
  have hx : LocallyIntegrable gx := locallyIntegrable_of_memLpLocOn_two hgx
  have hy : LocallyIntegrable gy := locallyIntegrable_of_memLpLocOn_two hgy
  have hf : LocallyIntegrable f := hOrientation.1.continuous.locallyIntegrable
  have hDiff : ∀ᵐ z, DifferentiableAt ℝ f z := by
    filter_upwards [hOrientation.2] with z hz
    by_contra hNotDiff
    rw [fderiv_zero_of_not_differentiableAt hNotDiff] at hz
    simp [ContinuousLinearMap.det] at hz
  have hX := RiemannDynamics.fderiv_ae_eq_weakDirDeriv hGrad.1
    (locallyIntegrableOn_univ.mpr hx) hDiff (Or.inl rfl) hf
  have hY := RiemannDynamics.fderiv_ae_eq_weakDirDeriv hGrad.2
    (locallyIntegrableOn_univ.mpr hy) hDiff (Or.inr rfl) hf
  refine ⟨gx, gy, hGrad, hx, hy, ?_⟩
  filter_upwards [hBel, hX, hY] with z hz hzX hzY
  have hOne : fderiv ℝ (memberSolutionMap G x y hSB hsmall) z 1 = gx z := hzX
  have hI : fderiv ℝ (memberSolutionMap G x y hSB hsmall) z I = gy z := hzY
  rw [RiemannDynamics.dzbar, RiemannDynamics.dz, hOne, hI] at hz
  simp only [one_div, one_mul] at hz
  simp only [div_eq_mul_inv]
  rw [mul_comm (gx z + I * gy z), mul_comm (gx z - I * gy z)]
  exact hz

end Bolza.NativeMemberMRMTWeakGradient
