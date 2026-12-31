/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

open Function MeasureTheory Set
open scoped Matrix UpperHalfPlane
open Bolza.SpectralTrace.SphericalTransformData

namespace Bolza.SpectralTrace.SphericalTransformJacobian

local instance planeVolumeIsAddHaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

private def chartDeriv (z : ℍ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![z.im * Real.exp (p.2 / 2), z.im * p.1 * (Real.exp (p.2 / 2) / 2);
        0, z.im * Real.exp p.2]).toContinuousLinearMap

private theorem hasFDerivAt_logChart (z : ℍ) (p : ℝ × ℝ) :
    HasFDerivAt (logChart z) (chartDeriv z p) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hhalf : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 2)
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa only [div_eq_mul_inv, mul_comm] using hsnd.const_mul ((2 : ℝ)⁻¹)
  unfold logChart chartDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert ((((hfst.const_mul z.im).mul hhalf.exp).const_add z.re).prodMk
    (hsnd.exp.const_mul z.im)) using 1
  apply ContinuousLinearMap.ext
  intro q
  apply Prod.ext <;> simp [div_eq_mul_inv] <;> ring

private theorem det_chartDeriv (z : ℍ) (p : ℝ × ℝ) :
    (chartDeriv z p).det = z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2 := by
  unfold chartDeriv
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, mul_zero, sub_zero]
  ring

private theorem abs_det_chartDeriv (z : ℍ) (p : ℝ × ℝ) :
    |(chartDeriv z p).det| = z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2 := by
  rw [det_chartDeriv]
  exact abs_of_nonneg (by positivity)

private theorem logChart_injective (z : ℍ) : Injective (logChart z) := by
  intro p q hpq
  have ht : p.2 = q.2 := Real.exp_injective (mul_left_cancel₀ z.im_pos.ne'
    (congrArg Prod.snd hpq))
  have hu : (z.im * p.1) * Real.exp (p.2 / 2) = (z.im * q.1) * Real.exp (p.2 / 2) := by
    have he : z.re + (z.im * p.1) * Real.exp (p.2 / 2) =
        z.re + (z.im * q.1) * Real.exp (q.2 / 2) := congrArg Prod.fst hpq
    rw [← ht] at he
    exact add_left_cancel he
  exact Prod.ext (mul_left_cancel₀ z.im_pos.ne'
    (mul_right_cancel₀ (Real.exp_pos _).ne' hu)) ht

private theorem range_logChart (z : ℍ) :
    range (logChart z) = {q : ℝ × ℝ | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact mul_pos z.im_pos (Real.exp_pos _)
  · intro hq
    have hq' : 0 < q.2 / z.im := div_pos hq z.im_pos
    let t := Real.log (q.2 / z.im)
    have ht : Real.exp t = q.2 / z.im := Real.exp_log hq'
    refine ⟨((q.1 - z.re) / (z.im * Real.exp (t / 2)), t), Prod.ext ?_ ?_⟩
    · change z.re + (z.im * ((q.1 - z.re) / (z.im * Real.exp (t / 2)))) *
          Real.exp (t / 2) = q.1
      field_simp [z.im_pos.ne', (Real.exp_pos (t / 2)).ne'] <;> ring
    · change z.im * Real.exp t = q.2
      rw [ht]
      field_simp [z.im_pos.ne']

/-- Substitution from positive-height Euclidean coordinates to `(u,t)`. -/
theorem integral_logChart (z : ℍ) (f : ℝ × ℝ → ℂ) :
    (∫ q in {q : ℝ × ℝ | 0 < q.2}, f q) =
      ∫ p, (z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2) • f (logChart z p) := by
  rw [← range_logChart z, ← image_univ]
  simpa only [setIntegral_univ, abs_det_chartDeriv] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun p _ => (hasFDerivAt_logChart z p).hasFDerivWithinAt)
      (logChart_injective z).injOn f)

/-- The same substitution for absolute integrability. -/
theorem integrableOn_logChart_iff (z : ℍ) (f : ℝ × ℝ → ℂ) :
    IntegrableOn f {q : ℝ × ℝ | 0 < q.2} ↔
      Integrable (fun p => (z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2) • f (logChart z p)) := by
  rw [← range_logChart z, ← image_univ]
  simpa only [integrableOn_univ, abs_det_chartDeriv] using
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun p _ => (hasFDerivAt_logChart z p).hasFDerivWithinAt)
      (logChart_injective z).injOn f)

end Bolza.SpectralTrace.SphericalTransformJacobian
