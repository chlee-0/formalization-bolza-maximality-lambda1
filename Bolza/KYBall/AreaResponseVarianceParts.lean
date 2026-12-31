/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseAperture
import Bolza.KYBall.AreaResponseVariance
import Bolza.KYBall.AreaResponseMemberData

noncomputable section

namespace Bolza.KYBall.AreaResponseVarianceParts

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open AreaResponseVarianceAlgebra AreaResponseVariancePointwise AreaResponseVariance
open scoped BigOperators ComplexConjugate ENNReal

variable {G : Geometry}

def evenPart (G : Geometry) (x y : Triple) (p : Space) : ℝ :=
  Surface.w G x 0 p + Surface.w G y 0 p

def oddPart (G : Geometry) (x y : Triple) (p : Space) : ℝ :=
  Surface.w G x y p - evenPart G x y p

private theorem direction_memLp (G : Geometry) (hS : S_B) (x y : Triple) :
    MemLp (Surface.w G x y) 2 (BolzaSpectralInput.nativeVolume G) := by
  letI : IsFiniteMeasure (BolzaSpectralInput.nativeVolume G) :=
    AreaResponseMemberData.volume_finite G
  have hm := (T3NativeAnalyticInputsBoundEq.measurable G x y).norm.pow_const 2
  apply MemLp.of_bound (μ := BolzaSpectralInput.nativeVolume G)
    hm.aestronglyMeasurable (T3NativeAnalyticInputsBoundEq.bound x y ^ 2)
  exact ae_of_all _ fun p => by
    change ‖‖T3NativeFullEnergy.nativeMu G x y p‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (_root_.sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G x y p) 2

private theorem basis_parts (G : Geometry) (x y : Triple) (p : Space)
    (hGram : Gram (fun i => Inputs.mu G i p) (Budgets.round p))
    (hUnit : AreaResponseVarianceAlgebra.sq (Budgets.round p) = 1)
    (hxy : T3NativeFullEnergy.nativeMu G x y p =
      combine (fun i => Inputs.mu G i p) x + Complex.I * combine (fun i => Inputs.mu G i p) y)
    (hx : T3NativeFullEnergy.nativeMu G x 0 p = combine (fun i => Inputs.mu G i p) x)
    (hy : T3NativeFullEnergy.nativeMu G y 0 p = combine (fun i => Inputs.mu G i p) y) :
    evenPart G x y p = Inputs.S G p / 2 *
        dot (Budgets.round p) (kernelApply x y (Budgets.round p)) ∧
      oddPart G x y p ^ 2 = Inputs.S G p ^ 2 * dot (Budgets.round p) (cross x y) ^ 2 := by
  let v : Fin 3 → ℂ := fun i => Inputs.mu G i p
  have ⟨hSum, hEven, hOdd⟩ := pointwise_parts_of_gram v (Budgets.round p) x y hGram hUnit
  have hOdd' : oddPart G x y p = 2 * (combine v x * conj (combine v y)).im := by
    unfold oddPart evenPart Surface.w
    rw [hxy, hx, hy, hSum, add_sub_cancel_left]
  constructor
  · unfold evenPart Surface.w
    rw [hx, hy]
    exact hEven
  · rw [hOdd']
    exact hOdd

private theorem mixed_integrable (G : Geometry) (hS : S_B) (x y : Triple) :
    Integrable (fun p => evenPart G x y p * oddPart G x y p)
      (BolzaSpectralInput.nativeVolume G) := by
  let he := (direction_memLp G hS x 0).add (direction_memLp G hS y 0)
  let ho := (direction_memLp G hS x y).sub he
  exact he.integrable_mul ho

theorem parts_of_upstream (G : Geometry) (hS : S_B) (x y : Triple)
    (hGram : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      Gram (fun i => Inputs.mu G i p) (Budgets.round p))
    (hν : ∀ x y : Triple, ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      T3NativeFullEnergy.nativeMu G x y p =
        combine (fun i => Inputs.mu G i p) x + Complex.I * combine (fun i => Inputs.mu G i p) y)
    (hParity : (∫ p, evenPart G x y p * oddPart G x y p
      ∂BolzaSpectralInput.nativeVolume G) = 0) :
    Parts (BolzaSpectralInput.nativeVolume G) (Inputs.S G) (Surface.w G x y)
      (evenPart G x y) (oddPart G x y) Budgets.round x y := by
  have hu (p : Space) : AreaResponseVarianceAlgebra.sq (Budgets.round p) = 1 :=
    AreaResponseAperture.round_unit p
  have hp : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      evenPart G x y p = Inputs.S G p / 2 *
        dot (Budgets.round p) (kernelApply x y (Budgets.round p)) ∧
      oddPart G x y p ^ 2 = Inputs.S G p ^ 2 * dot (Budgets.round p) (cross x y) ^ 2 := by
    filter_upwards [hGram, hν x y, hν x 0, hν y 0] with p hg hxy hx hy
    have hzero : combine (fun i => Inputs.mu G i p) 0 = 0 := by simp [combine]
    simp only [hzero, mul_zero, add_zero] at hx hy
    exact basis_parts G x y p hg (hu p) hxy hx hy
  have he := (direction_memLp G hS x 0).add (direction_memLp G hS y 0)
  have ho := (direction_memLp G hS x y).sub he
  refine ⟨ae_of_all _ hu, ae_of_all _ (fun p => by unfold oddPart; ring),
    hp.mono (fun _ h => h.1), hp.mono (fun _ h => h.2), he.integrable_sq,
    ho.integrable_sq, mixed_integrable G hS x y, hParity⟩

end Bolza.KYBall.AreaResponseVarianceParts
