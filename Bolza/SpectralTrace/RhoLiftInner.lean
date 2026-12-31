/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoLiftPairingDensity
import Bolza.SpectralTrace.RhoLiftPairingIntegral

/-! The mixed inner product of two lifts on the triangle is the native pairing divided by 48. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoLiftInner

open GluedCurve MeasureTheory
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open RhoLiftBase (Intertwiner)
open RhoLiftL2
open scoped UpperHalfPlane BigOperators InnerProductSpace ComplexConjugate

local notation "e" => Pi.basisFun ℝ (Fin 3)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (T U : Intertwiner B)

theorem inner_liftL2 :
    inner ℂ (liftL2 B T) (liftL2 B U) =
      (((1 / 48 : ℝ) * ∑ i, inner ℝ (T (e i)) (U (e i)) : ℝ) : ℂ) := by
  have hpair := RhoLiftPairingDensity.inner_eq_integral_of_ae
    (volume.restrict orientedFundamentalPolygon) (liftL2 B T) (liftL2 B U)
    (fun z i => (T (e i)) ((geometry B).projection z))
    (fun z i => (U (e i)) ((geometry B).projection z))
    (liftL2_ae B T) (liftL2_ae B U)
  exact hpair.trans (congrArg (fun r : ℝ => (r : ℂ))
    (RhoLiftPairingIntegral.integral_on_triangle B T U))

theorem liftL2_norm_sq : ‖liftL2 B T‖ ^ 2 = (1 / 48 : ℝ) * ∑ i, ‖T (e i)‖ ^ 2 := by
  calc
    _ = Complex.re (inner ℂ (liftL2 B T) (liftL2 B T)) := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      rw [inner_liftL2 B T T, Complex.ofReal_re]
      simp only [real_inner_self_eq_norm_sq]

theorem liftL2_ne_zero (hT : T ≠ 0) : liftL2 B T ≠ 0 := by
  intro hzero
  have h := liftL2_norm_sq B T
  rw [hzero, norm_zero, zero_pow (by decide +kernel : (2 : ℕ) ≠ 0)] at h
  have hs : (∑ i, ‖T (e i)‖ ^ 2) = 0 := by linarith
  apply hT
  apply Representation.IntertwiningMap.ext
  apply (Pi.basisFun ℝ (Fin 3)).ext
  intro i
  change T (e i) = 0
  have hb : ‖T (e i)‖ ^ 2 ≤ ∑ j, ‖T (e j)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖T (e j)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hs] at hb
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (T (e i))])

end Bolza.SpectralTrace.RhoLiftInner
