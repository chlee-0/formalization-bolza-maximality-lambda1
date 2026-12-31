/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZRU2Algebra

/-! Cubic trial normalization for the native first-variation corrector entry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZQ1Normalization

open GluedCurve MeasureTheory
open scoped ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open BoundCertificate.NativeVariation (q1 q1_bilinear)
open NativeFrameRemainingBounds (trialCorrector)
open private trialSquare_mul from Bolza.KYBall.KYNativeZRU2Algebra

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- The trial and its squared-difference corrector contribute one and two powers of the common scale. -/
theorem entry_scale (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (nu : Space → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hMeas : AEStronglyMeasurable nu μ[G]) (hCap : ∀ᵐ p ∂μ[G], ‖nu p‖ ≤ K)
    (t : Fin 3 → Space → ℝ) (ht : ∀ j, ContMDiff P IR 1 (t j))
    (a : ℝ) (ha : ∀ j, ContMDiff P IR 1 (fun p => a * t j p))
    (i : Fin 3) (u : Reference.H1 G A) :
    q1 (G := G) (A := A) nu (a • u) (trialCorrector (fun j p => a * t j p) ha i) =
      a ^ 3 * q1 (G := G) (A := A) nu u (trialCorrector t ht i) := by
  have hCorrector : trialCorrector (G := G) (A := A) (fun j p => a * t j p) ha i =
      a ^ 2 • trialCorrector t ht i := by
    unfold trialCorrector
    rw [trialSquare_mul G A _ (ht (i + 1)) a (ha (i + 1)),
      trialSquare_mul G A _ (ht (i + 2)) a (ha (i + 2)), smul_sub]
  obtain ⟨B, hB, _⟩ := q1_bilinear (G := G) (A := A) nu K hK hMeas hCap
  rw [hCorrector, ← hB, ← hB]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The positive unit-mass scale and the raw field scale give the Q1 denominator. -/
theorem normalized_entry_bound (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (nu : Space → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hMeas : AEStronglyMeasurable nu μ[G]) (hCap : ∀ᵐ p ∂μ[G], ‖nu p‖ ≤ K)
    (t : Fin 3 → Space → ℝ) (ht : ∀ j, ContMDiff P IR 1 (t j))
    {a m n I : ℝ} (ha : ∀ j, ContMDiff P IR 1 (fun p => a * t j p))
    (ha₀ : 0 < a) (hm : 0 < m) (hn : 0 < n) (hScale : a ^ 2 * m ^ 2 = 1)
    (i : Fin 3) (u : Reference.H1 G A)
    (hRaw : n * q1 (G := G) (A := A) nu u (trialCorrector t ht i) = I)
    (hBound : 1.8541 < I / (m ^ 3 * n)) :
    1.8541 < q1 (G := G) (A := A) nu (a • u) (trialCorrector (fun j p => a * t j p) ha i) := by
  have hUnit : a * m = 1 := (sq_eq_sq₀ (mul_nonneg ha₀.le hm.le) (by norm_num)).mp
    (by rw [mul_pow, hScale, one_pow])
  have hCube : a ^ 3 * m ^ 3 = 1 := by rw [← mul_pow, hUnit, one_pow]
  have hEq : q1 (G := G) (A := A) nu (a • u) (trialCorrector (fun j p => a * t j p) ha i) =
      I / (m ^ 3 * n) := by
    apply (eq_div_iff (by positivity : m ^ 3 * n ≠ 0)).2
    rw [entry_scale G A nu hK hMeas hCap t ht a ha i u]
    calc
      _ = (a ^ 3 * m ^ 3) * (n * q1 (G := G) (A := A) nu u (trialCorrector t ht i)) := by ring
      _ = _ := by rw [hCube, hRaw, one_mul]
  rwa [hEq]

end Bolza.KYBall.KYNativeZQ1Normalization

#print axioms Bolza.KYBall.KYNativeZQ1Normalization.entry_scale
#print axioms Bolza.KYBall.KYNativeZQ1Normalization.normalized_entry_bound
