/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYCoarseBranchMotion
import Bolza.KYBall.KYSchwarzianMobius

/-! The local Schwarzian is independent of the ordinary coarse inverse branch
on the actual native developing cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarseBranchSchwarzian

open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (triangleGroup rotation halfTurn)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open R2CCyclicCoverIdentification (betaC)
open OctagonMarkedDeveloping (comparisonIsometry)
open R2AOctagonGenerators.MatrixBase (R H)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open KYRatioSchwarzian (schwarzian logDerivative)
open KYSchwarzianMobius (mobius)

private theorem schwarzian_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    schwarzian f z = schwarzian g z := by
  have hd : logDerivative (deriv f) =ᶠ[𝓝 z] logDerivative (deriv g) := by
    filter_upwards [h.deriv.eventuallyEq_nhds] with w hw
    unfold logDerivative
    rw [hw.deriv_eq, hw.self_of_nhds]
  unfold schwarzian
  rw [hd.deriv_eq, hd.self_of_nhds]

/-- In the affine upper-half-plane chart, changing a local branch of the
actual ordinary projection leaves its Schwarzian unchanged. -/
theorem eq_of_same_value (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) {z : ℂ} {f g : ℂ → ℍ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hgA : AnalyticAt ℂ (fun w => (g w : ℂ)) z)
    (hgD : deriv (fun w => (g w : ℂ)) z ≠ 0)
    (hOrd : betaC (G.projection (comparisonIsometry G F (f z))) ∈ branchValuesᶜ)
    (h : (fun w => betaC (G.projection (comparisonIsometry G F (g w)))) =ᶠ[𝓝 z]
      (fun w => betaC (G.projection (comparisonIsometry G F (f w))))) :
    schwarzian (fun w => (f w : ℂ)) z = schwarzian (fun w => (g w : ℂ)) z := by
  obtain ⟨a, ha⟩ := KYCoarseBranchMotion.eventually_triangleMotion_of_same_value G F hf hg hOrd h
  have hle : triangleGroup ≤ nativeSL2.range := by
    rw [triangleGroup, Subgroup.closure_le]
    intro k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl
    · exact ⟨R, rfl⟩
    · exact ⟨H, rfl⟩
  obtain ⟨m, hm⟩ := hle a.property
  have hNear : (fun w => (f w : ℂ)) =ᶠ[𝓝 z]
      mobius (m 0 0 : ℂ) (m 0 1 : ℂ) (m 1 0 : ℂ) (m 1 1 : ℂ) ∘ (fun w => (g w : ℂ)) := by
    filter_upwards [ha] with w hw
    rw [hw, ← hm, nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply, Function.comp_apply, mobius]
  have hden : (m 1 0 : ℂ) * (g z : ℂ) + (m 1 1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ m) (g z)
  have hdet : (m 0 0 : ℂ) * (m 1 1 : ℂ) - (m 0 1 : ℂ) * (m 1 0 : ℂ) ≠ 0 := by
    have hreal : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using m.property
    exact ne_of_eq_of_ne (by exact_mod_cast hreal) one_ne_zero
  rw [schwarzian_congr hNear, KYSchwarzianMobius.postcompose hgA hgD hden hdet]

end Bolza.KYBall.KYCoarseBranchSchwarzian

#print axioms Bolza.KYBall.KYCoarseBranchSchwarzian.eq_of_same_value
