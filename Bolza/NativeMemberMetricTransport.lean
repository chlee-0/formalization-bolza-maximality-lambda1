/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberCoverBers
public import Bolza.NativeMemberMetricScale
import Bolza.WPNativeHarmonicPullback
import Mathlib.Tactic.Ring

/-! Tangent transport of the descended metric weight in the original atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberMetricTransport

open Bundle Complex CurveAtlas GluedCurve WPNativeBeltramiDifferential WPNativeBolzaEvaluation
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold UpperHalfPlane

local notation "C" => 𝓘(ℝ, ℂ)
local notation "direction" => T3NativeWPUnits.normalizedDirection
local notation "cover" => MeasurableFrame.canonicalCover

/-- The derivative of the plane expression acts on the actual singleton-chart
coordinates of the tangent. -/
theorem plane_derivative_apply (F : ℍ → ℍ) (z : ℍ) (v : TangentSpace C z)
    (hF : MDifferentiableAt C C F z)
    (hD : DifferentiableAt ℝ (upperExpression F) (z : ℂ)) :
    fderiv ℝ (upperExpression F) (z : ℂ) (ThinPartFermiCovering.complexTangent z v) =
      ThinPartFermiCovering.complexTangent (F z) (mfderiv C C F z v) := by
  let coeH : ℍ → ℂ := fun w => w
  have hComp : upperExpression F ∘ coeH = coeH ∘ F :=
    funext (upperExpression_apply F)
  have hCoe := ThinPartFermiCovering.coe_analytic.mdifferentiable (by simp)
  have hLeft := mfderiv_comp_apply_of_eq z hD.mdifferentiableAt (hCoe z) rfl v
  have hRight := mfderiv_comp_apply_of_eq z (hCoe (F z)) hF rfl v
  rw [mfderiv_eq_fderiv, hComp] at hLeft
  exact hLeft.symm.trans hRight

set_option maxHeartbeats 2000000 in
/-- The preferred planar coefficient is the literal chart coefficient times
the phase of the projection differential in that chart. -/
theorem member_coefficient_chart (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (i : Bool) (k : Kind) (z : ℍ) (hp : G.projection z ∈ (chart i k).source) :
    NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) =
      (T3QuadraticDictionary.mu G (direction G x y)) i k ⟨G.projection z, hp⟩ *
        (conj (WPNativeCoverDifferential.coordinateDifferential G.projection i k z hp 1) /
          WPNativeCoverDifferential.coordinateDifferential G.projection i k z hp 1) := by
  letI := normedGroup hSB G
  letI := normedSpace hSB G
  let F := T3QuadraticDictionary.field G (direction G x y)
  unfold NativeMemberCoverBers.memberCoefficient
  rw [WPNativePlanarBeltramiRepresentatives.preferred_coe,
    WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery cover G.rho G.compatible
      G.positive G.measurable G.metric G.assembled G.group G.disjoint G.analytic G.projection
      G.quotient G.projection_eq G.localDiffeo G.pullback systole systole_pos
      (c1_systole_lower hSB G) G.signBase G.signPositive F z]
  rw [WPNativeHarmonicPullback.fieldCoefficient_phase G.projection G.localDiffeo
    cover G.rho G.compatible G.positive G.metric G.assembled G.pullback
    G.signBase G.signPositive F i k z hp, T3QuadraticDictionary.field_coefficients]

private theorem upperMetric_complex (z : ℍ) (v u : ℂ) :
    ThinPartFermi.upperMetric z (Complex.equivRealProdCLM v) (Complex.equivRealProdCLM u) =
      inner ℝ v u / z.im ^ 2 := by
  rw [WPNativeCoverDifferential.real_inner_coordinates]
  rfl

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
/-- The planar pairing identifies the exact member metric on the original
projection tangents after applying the chart phase and density laws. -/
theorem pairing_on_projection (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (phi : Space → ℝ)
    (z w : ℍ) (L : ℂ →L[ℝ] ℂ)
    (hL : antiPart L = NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) * linearPart L)
    (hScale : LocalMaximalityCurveMetric.weight phi (G.projection z) =
      normSq (linearPart L) * z.im ^ 2 / w.im ^ 2)
    (v u : ℂ) :
    (LocalMaximalityCurveMetric.bundle (g0 := G.metric)
      (T3QuadraticDictionary.mu G (direction G x y))
      (T3QuadraticDictionary.mu_compatible G (direction G x y))
      cover phi (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner
      (G.projection z)
      (mfderiv C C G.projection z ((ThinPartFermiCovering.complexTangent z).symm v))
      (mfderiv C C G.projection z ((ThinPartFermiCovering.complexTangent z).symm u)) =
    ThinPartFermi.upperMetric w (Complex.equivRealProdCLM (L v)) (Complex.equivRealProdCLM (L u)) := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover (G.projection z)
  let d := WPNativeCoverDifferential.coordinateDifferential G.projection i k z hp
  let a := d 1
  let μ := (T3QuadraticDictionary.mu G (direction G x y)) i k ⟨G.projection z, hp⟩
  let m := NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ)
  let ρ := G.rho i k ⟨G.projection z, hp⟩
  let q := LocalMaximalityCurveMetric.weight phi (G.projection z)
  let hμ := (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1
  have hd (t : ℂ) : d t = a * t :=
    WPNativeCoverOrientation.actual_positive_whole G.projection G.localDiffeo cover
      G.rho G.compatible G.positive G.metric G.assembled G.pullback G.signBase G.signPositive i k z hp t
  have ha : a ≠ 0 := WPNativeCoverDifferential.actual_first_nonzero G.projection cover
    G.rho G.compatible G.positive G.metric G.assembled G.pullback hp
  have hPhase : m * a = μ * conj a := by
    change NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) * a = _
    rw [member_coefficient_chart G x y hSB i k z hp]
    change (μ * (conj a / a)) * a = _
    rw [mul_assoc, div_mul_cancel₀ _ ha]
  have hVector (t : ℂ) : d t + μ * conj (d t) = a * (t + m * conj t) := by
    rw [hd t, map_mul]
    calc
      _ = a * t + (μ * conj a) * conj t := by ring
      _ = _ := by rw [← hPhase]; ring
  have hDensity : ρ * ‖a‖ ^ 2 = 1 / z.im ^ 2 := by
    have h := WPNativeCoverDifferential.metric_identity G.projection cover G.rho
      G.compatible G.metric G.assembled G.pullback hp 1 1
    simpa [ρ, a, d, real_inner_self_eq_norm_sq] using h
  have hPair := NativeMemberMetricScale.pairing_of_weight L m v u z.im w.im q
    z.im_pos w.im_pos hL hScale
  letI := LocalMaximalityCurveMetric.bundle (g0 := G.metric)
    (T3QuadraticDictionary.mu G (direction G x y))
    (T3QuadraticDictionary.mu_compatible G (direction G x y)) cover phi hμ
  change inner ℝ (mfderiv C C G.projection z ((ThinPartFermiCovering.complexTangent z).symm v))
    (mfderiv C C G.projection z ((ThinPartFermiCovering.complexTangent z).symm u)) = _
  rw [LocalMaximalityCurveMetric.chart_inner (g0 := G.metric)
    (T3QuadraticDictionary.mu G (direction G x y))
    (T3QuadraticDictionary.mu_compatible G (direction G x y))
    cover G.rho G.compatible G.assembled phi hμ i k (G.projection z) hp,
    ← WPNativeCoverDifferential.coordinateDifferential_apply G.projection i k z hp v,
    ← WPNativeCoverDifferential.coordinateDifferential_apply G.projection i k z hp u,
    upperMetric_complex, hPair]
  change q * ρ * inner ℝ (d v + μ * conj (d v)) (d u + μ * conj (d u)) = _
  rw [hVector v, hVector u, FrameChange.inner_multiply]
  calc
    _ = q * (ρ * ‖a‖ ^ 2) * inner ℝ (v + m * conj v) (u + m * conj u) := by ring
    _ = _ := by rw [hDensity]; ring

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
/-- Metric transport for the literal marked projection `G.projection ∘ U.symm`.
The planar derivative and scalar weight refer to the same homeomorphism `U`. -/
theorem transported_metric_pullback (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) (U : ℍ ≃ₜ ℍ)
    (phi : Space → ℝ)
    (hU : ∀ z, MDifferentiableAt C C U z) (hUi : ∀ z, MDifferentiableAt C C U.symm z)
    (hPlane : ∀ z : ℍ, DifferentiableAt ℝ (upperExpression U) (z : ℂ))
    (hBeltrami : ∀ z : ℍ, let L := fderiv ℝ (upperExpression U) (z : ℂ)
      antiPart L = NativeMemberCoverBers.memberCoefficient G x y hSB (z : ℂ) * linearPart L)
    (hScale : ∀ z : ℍ, LocalMaximalityCurveMetric.weight phi (G.projection z) =
      normSq (linearPart (fderiv ℝ (upperExpression U) (z : ℂ))) * z.im ^ 2 / (U z).im ^ 2) :
    ∀ (q : ℍ) (v u : TangentSpace C q),
      (LocalMaximalityCurveMetric.bundle (g0 := G.metric)
        (T3QuadraticDictionary.mu G (direction G x y))
        (T3QuadraticDictionary.mu_compatible G (direction G x y)) cover phi
        (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner
        ((G.projection ∘ U.symm) q)
        (mfderiv C C (G.projection ∘ U.symm) q v)
        (mfderiv C C (G.projection ∘ U.symm) q u) =
      ThinPartFermi.upperMetric q (ThinPartFermiCovering.realTangent q v)
        (ThinPartFermiCovering.realTangent q u) := by
  intro q
  obtain ⟨z, rfl⟩ := U.surjective q
  intro v u
  let V := mfderiv C C U.symm (U z)
  let L := fderiv ℝ (upperExpression U) (z : ℂ)
  have hProjection := (WPNativeCoverCoordinates.cover_analytic G.projection
    G.localDiffeo).mdifferentiable (by simp)
  have hComp (t : TangentSpace C (U z)) :
      mfderiv C C (G.projection ∘ U.symm) (U z) t = mfderiv C C G.projection z (V t) :=
    mfderiv_comp_apply_of_eq (U z) (hProjection z) (hUi (U z)) (U.symm_apply_apply z) t
  have hId : (U ∘ U.symm : ℍ → ℍ) = id := funext U.apply_symm_apply
  have hInv (t : TangentSpace C (U z)) : mfderiv C C U z (V t) = t := by
    have h := mfderiv_comp_apply_of_eq (U z) (hU z) (hUi (U z)) (U.symm_apply_apply z) t
    rw [hId, mfderiv_id, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hForward (t : TangentSpace C (U z)) :
      L (ThinPartFermiCovering.complexTangent z (V t)) =
        ThinPartFermiCovering.complexTangent (U z) t := by
    rw [plane_derivative_apply U z (V t) (hU z) (hPlane z), hInv t]
  have h := pairing_on_projection G x y hSB hsmall phi z (U z) L (hBeltrami z) (hScale z)
    (ThinPartFermiCovering.complexTangent z (V v)) (ThinPartFermiCovering.complexTangent z (V u))
  have hCoordinate (t : TangentSpace C (U z)) :
      (ThinPartFermiCovering.complexTangent z).symm
        (ThinPartFermiCovering.complexTangent z (V t)) = V t :=
    (ThinPartFermiCovering.complexTangent z).symm_apply_apply (V t)
  rw [hCoordinate v, hCoordinate u] at h
  rw [hComp v, hComp u]
  have hPoint : G.projection (U.symm (U z)) = G.projection z :=
    congrArg G.projection (U.symm_apply_apply z)
  let pairingAt (p : Space) : ℝ :=
    (LocalMaximalityCurveMetric.bundle (g0 := G.metric)
      (T3QuadraticDictionary.mu G (direction G x y))
      (T3QuadraticDictionary.mu_compatible G (direction G x y)) cover phi
      (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner p
      (mfderiv C C G.projection z (V v)) (mfderiv C C G.projection z (V u))
  change pairingAt (G.projection (U.symm (U z))) = _
  refine (congrArg pairingAt hPoint).trans ?_
  simpa only [pairingAt, hForward, ThinPartFermiCovering.realTangent,
    ContinuousLinearEquiv.trans_apply] using h

end Bolza.NativeMemberMetricTransport

#print axioms Bolza.NativeMemberMetricTransport.plane_derivative_apply
#print axioms Bolza.NativeMemberMetricTransport.member_coefficient_chart
#print axioms Bolza.NativeMemberMetricTransport.pairing_on_projection
#print axioms Bolza.NativeMemberMetricTransport.transported_metric_pullback
