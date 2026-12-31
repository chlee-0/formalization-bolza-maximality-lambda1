/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The pairing of complex L² vectors represented by tuples of real functions. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftPairingDensity

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

private theorem inner_real_tuple (a b : Fin 3 → ℝ) :
    inner ℂ (WithLp.toLp 2 (fun i => (a i : ℂ)) : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 (fun i => (b i : ℂ))) = (↑(∑ i, a i * b i) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.toLp_apply, RCLike.inner_apply, Complex.ofReal_mul]
  rw [Complex.conj_ofReal]
  exact mul_comm _ _

theorem integral_mul_eq_inner {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : Lp ℝ 2 μ) :
    (∫ x, a x * b x ∂μ) = inner ℝ a b := by
  rw [L2.inner_def (𝕜 := ℝ) a b]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (Real.inner_apply (a x) (b x)).symm))

theorem inner_eq_integral_of_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v w : Lp (EuclideanSpace ℂ (Fin 3)) 2 μ) (a b : X → Fin 3 → ℝ)
    (hv : (v : X → EuclideanSpace ℂ (Fin 3)) =ᵐ[μ]
      fun z => WithLp.toLp 2 (fun i => (a z i : ℂ)))
    (hw : (w : X → EuclideanSpace ℂ (Fin 3)) =ᵐ[μ]
      fun z => WithLp.toLp 2 (fun i => (b z i : ℂ))) :
    inner ℂ v w = (↑(∫ z, ∑ i, a z i * b z i ∂μ) : ℂ) := by
  calc
    _ = ∫ z, inner ℂ (v z) (w z) ∂μ := L2.inner_def v w
    _ = ∫ z, (↑(∑ i, a z i * b z i) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv, hw] with z hz h'z
      rw [hz, h'z]
      exact inner_real_tuple (a z) (b z)
    _ = _ := integral_complex_ofReal

end Bolza.SpectralTrace.RhoLiftPairingDensity
