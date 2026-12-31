/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxTopComponents

noncomputable section

namespace Bolza.KYBall.Statement

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily

/-- The essential supremum of the actual harmonic coefficient in the native area. -/
def k (G : Geometry) (x y : Fin 3 → ℝ) : ℝ :=
  (eLpNormEssSup (T3NativeFullEnergy.nativeMu G x y)
    (BolzaSpectralInput.nativeVolume G)).toReal

theorem k_le_bound (G : Geometry) (hS : S_B) (x y : Fin 3 → ℝ) :
    k G x y ≤ T3NativeAnalyticInputsBoundEq.bound x y := by
  have hb := T3NativeAnalyticInputsBoundEq.bound_nonneg x y
  have he := eLpNormEssSup_le_of_ae_bound (μ := BolzaSpectralInput.nativeVolume G)
    (ae_of_all _ (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G x y))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hb)

theorem ae_le_k (G : Geometry) (hS : S_B) (x y : Fin 3 → ℝ) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ k G x y := by
  have he := eLpNormEssSup_le_of_ae_bound (μ := BolzaSpectralInput.nativeVolume G)
    (ae_of_all _ (T3NativeAnalyticInputsBoundEq.pointwise_bound hS G x y))
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  filter_upwards [ae_le_eLpNormEssSup (f := T3NativeFullEnergy.nativeMu G x y)
    (μ := BolzaSpectralInput.nativeVolume G)] with p hp
  exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono hfinite hp)

/-- Euclidean distance in the splitting coordinates once K2 identifies the kernel.
The radial scale is the harmonic-chart tangent norm. -/
def s (t : ℝ) (yh : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (TraceQuadSlot.sq (t • T3Corrector.DT yh))

/-- The KY decrease evaluated on every member in the existing coefficient family. -/
def KYDecrease (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (R : ℝ) : Prop :=
  ∀ (t : ℝ) (xh yh : Fin 3 → ℝ), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    ∀ (hs : T3NativeAnalyticInputsBoundEq.bound
      (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1)
      (m : MemberCover G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) hS hs),
      k G (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) < 1 ∧
      (1 / 10 - t ^ 2) * max (s t yh) (t ^ 2) <
        BolzaSpectralInput.lambdaB G A - memberLambda m

theorem coefficientDecrease_of_kyDecrease (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) {R : ℝ}
    (hR : R ≤ 3 / 10) (h : KYDecrease G A hS R) :
    LocalMaxTopComponents.CoefficientDecrease G A hS R := by
  intro t xh yh ht htR hu hs m
  have ht' := htR.trans hR
  have hsq : t ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 3 / 10 + t by linarith)]
  have hpos : 0 < (1 / 10 - t ^ 2) * max (s t yh) (t ^ 2) :=
    mul_pos (by linarith) ((sq_pos_of_pos ht).trans_le (le_max_right _ _))
  exact sub_pos.mp (hpos.trans (h t xh yh ht htR hu hs m).2)

end Bolza.KYBall.Statement
