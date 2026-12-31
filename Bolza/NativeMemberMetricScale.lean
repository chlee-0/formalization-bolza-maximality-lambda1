/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LocalMaximalityCurveMetric
public import Bolza.WPNativeBolzaEvaluation
public import Bolza.WPNativeBeltramiDifferential
public import Bolza.WPNativeQuadraticPullback
import Bolza.WPNativeHarmonicPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberMetricScale

open Complex GluedCurve WPNativeBeltramiDifferential
open scoped ComplexConjugate InnerProductSpace UpperHalfPlane

/-- The complex-linear chain law and the two hyperbolic height laws preserve
the scalar ratio of the pulled-back and unscaled distorted metrics. -/
theorem ratio_eq_of_chain (a a' d e : ℂ) (h h' k k' : ℝ)
    (hk : 0 < k) (hk' : 0 < k')
    (hChain : a' * d = e * a)
    (hBase : normSq d * h ^ 2 = h' ^ 2)
    (hTarget : normSq e * k ^ 2 = k' ^ 2) :
    normSq a' * h' ^ 2 / k' ^ 2 = normSq a * h ^ 2 / k ^ 2 := by
  have hNorm := congrArg normSq hChain
  simp only [normSq_mul] at hNorm
  apply (div_eq_div_iff (pow_ne_zero 2 hk'.ne') (pow_ne_zero 2 hk.ne')).2
  rw [← hBase, ← hTarget]
  calc
    normSq a' * (normSq d * h ^ 2) * k ^ 2 =
        (normSq a' * normSq d) * h ^ 2 * k ^ 2 := by ring
    _ = _ := by rw [hNorm]; ring

/-- Descend half the logarithm of the positive scalar ratio through the actual
base projection. The base height identity comes from the existing cover metric.
The chain and target height laws concern the conjugated deck maps of U. -/
theorem exists_metric_scale (G : WPNativeBolzaEvaluation.Geometry) (U : ℍ ≃ₜ ℍ)
    (a : ℍ → ℂ) (ha : ∀ z, a z ≠ 0)
    (e : G.group → ℍ → ℂ)
    (hChain : ∀ (g : G.group) (z : ℍ),
      a ((g : ℍ ≃ᵢ ℍ) z) * WPNativeQuadraticPullback.deckDerivative (g : ℍ ≃ᵢ ℍ) z =
        e g z * a z)
    (hTarget : ∀ (g : G.group) (z : ℍ),
      normSq (e g z) * (U z).im ^ 2 = (U ((g : ℍ ≃ᵢ ℍ) z)).im ^ 2) :
    ∃ phi : Space → ℝ, ∀ z : ℍ,
      LocalMaximalityCurveMetric.weight phi (G.projection z) =
        normSq (a z) * z.im ^ 2 / (U z).im ^ 2 := by
  let ratio (z : ℍ) : ℝ := normSq (a z) * z.im ^ 2 / (U z).im ^ 2
  have hPos (z : ℍ) : 0 < ratio z :=
    div_pos (mul_pos (normSq_pos.mpr (ha z)) (pow_pos z.im_pos 2))
      (pow_pos (U z).im_pos 2)
  have hFiber (z w : ℍ) (hzw : G.projection z = G.projection w) : ratio w = ratio z := by
    obtain ⟨g, rfl⟩ := (WPNativeComplexCover.actual_fiber_iff G.group G.projection G.quotient
      G.projection_eq z w).mp hzw
    have hDensity := WPNativeHarmonicPullback.actual_deck_density G.projection G.localDiffeo
      MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.metric G.assembled
      G.pullback G.signBase G.signPositive G.group G.quotient G.projection_eq g z
    have hBase := (div_eq_div_iff (pow_ne_zero 2 ((g : ℍ ≃ᵢ ℍ) z).im_ne_zero)
      (pow_ne_zero 2 z.im_ne_zero)).mp hDensity
    rw [Complex.sq_norm, one_mul] at hBase
    exact ratio_eq_of_chain _ _ _ _ _ _ _ _ (U z).im_pos (U ((g : ℍ ≃ᵢ ℍ) z)).im_pos
      (hChain g z) hBase (hTarget g z)
  let s : Space → ℍ := fun p =>
    Classical.choose (WPNativeComplexCover.actual_surjective G.group G.projection
      G.quotient G.projection_eq p)
  have hs (p : Space) : G.projection (s p) = p :=
    Classical.choose_spec (WPNativeComplexCover.actual_surjective G.group G.projection
      G.quotient G.projection_eq p)
  refine ⟨fun p => Real.log (ratio (s p)) / 2, ?_⟩
  intro z
  change Real.exp (2 * (Real.log (ratio (s (G.projection z))) / 2)) = ratio z
  rw [show 2 * (Real.log (ratio (s (G.projection z))) / 2) =
    Real.log (ratio (s (G.projection z))) by ring,
    Real.exp_log (hPos _), hFiber z _ (hs _).symm]

/-- The planar Beltrami differential pulls back the hyperbolic pairing to the
distorted source pairing with the descended scalar weight. -/
theorem pairing_of_weight (L : ℂ →L[ℝ] ℂ) (μ v w : ℂ) (h k q : ℝ)
    (hh : 0 < h) (hk : 0 < k)
    (hMu : antiPart L = μ * linearPart L)
    (hWeight : q = normSq (linearPart L) * h ^ 2 / k ^ 2) :
    inner ℝ (L v) (L w) / k ^ 2 =
      (q / h ^ 2) * inner ℝ (v + μ * conj v) (w + μ * conj w) := by
  have hApply (u : ℂ) : L u = linearPart L * (u + μ * conj u) := by
    rw [decomposition, hMu]
    ring
  rw [hApply v, hApply w, FrameChange.inner_multiply, Complex.sq_norm, hWeight]
  field_simp [hh.ne', hk.ne'] <;> ring

end Bolza.NativeMemberMetricScale

#print axioms Bolza.NativeMemberMetricScale.ratio_eq_of_chain
#print axioms Bolza.NativeMemberMetricScale.exists_metric_scale
#print axioms Bolza.NativeMemberMetricScale.pairing_of_weight
