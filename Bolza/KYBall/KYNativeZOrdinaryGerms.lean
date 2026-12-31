/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMarkedScale
import Bolza.KYBall.KYCoarsePotential

/-! The fixed marked inverse gives regular local inverse germs over the
ordinary values of its eighth-power coarse projection. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZOrdinaryGerms

open Filter Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (triangleGroup pTriangle r)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark)
open KYNativeZMarkedScale (markedInverse)
open ThinPartCayleySchwarz (fromDisk)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

private theorem projection_of_marked_motion (e : ℍ ≃ᵢ ℍ)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) (z : ℍ) :
    pTriangle (e z) = pTriangle z := by
  symm
  apply (ambientProjection_eq_iff triangleGroup z (e z)).mpr
  rcases he with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨r ^ 4, rfl⟩

/-- The chosen marked inverse is regular at ordinary points sufficiently
close to the center and lifts the coarse map on a neighborhood of each point. -/
theorem eventually_regular (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4) :
    let f := markedInverse G F e hc he
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      u ≠ 0 ∧ 1 - u ^ 8 ≠ 0 ∧ AnalyticAt ℂ f u ∧ deriv f u ≠ 0 ∧ ‖f u‖ < 1 ∧
      (fun v => N.map (pTriangle (fromDisk UpperHalfPlane.I (f v)))) =ᶠ[𝓝 u]
        fun v => ((v ^ 8 : ℂ) : OnePoint ℂ) := by
  let f := markedInverse G F e hc he
  obtain ⟨hf, hd, hInv⟩ :=
    Classical.choose_spec (KYNativeZCenterInverse.exists_ramified_inverse G F e hc he)
  change AnalyticAt ℂ f 0 at hf
  change deriv f 0 ≠ 0 at hd
  obtain ⟨hZero, _⟩ := KYNativeZInverseOdd.centered_inverse_data G F e hc he hf hd hInv
  have hProj : (fun v => N.map (pTriangle (fromDisk UpperHalfPlane.I (f v)))) =ᶠ[𝓝 (0 : ℂ)]
      fun v => ((v ^ 8 : ℂ) : OnePoint ℂ) := by
    have h := KYNativeZInverseOdd.coarse_value_of_marked_inverse G F e hc he hf hd hInv
    filter_upwards [h] with v hv
    simpa only [projection_of_marked_motion e he] using hv
  have hDisk : ∀ᶠ v in 𝓝 (0 : ℂ), ‖f v‖ < 1 :=
    (hf.continuousAt.norm).eventually_lt continuousAt_const (by simp [hZero])
  have hDen : ∀ᶠ v : ℂ in 𝓝 0, 1 - v ^ 8 ≠ 0 := by
    have hCont : Continuous (fun v : ℂ => 1 - v ^ 8) := continuous_const.sub (continuous_id.pow 8)
    exact hCont.continuousAt.eventually_ne (by simp)
  filter_upwards [self_mem_nhdsWithin, hDen.filter_mono nhdsWithin_le_nhds,
    hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hf.deriv.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds,
    hDisk.filter_mono nhdsWithin_le_nhds, hProj.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds]
    with u hu h₁ hua hud hD hP
  exact ⟨hu, h₁, hua, hud, hD, hP⟩

end Bolza.KYBall.KYNativeZOrdinaryGerms

#print axioms Bolza.KYBall.KYNativeZOrdinaryGerms.eventually_regular
