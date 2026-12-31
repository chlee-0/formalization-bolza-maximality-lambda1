/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Surface

noncomputable section

namespace Bolza.KYBall.ConformalBounds

open GluedCurve WPNativeBolzaEvaluation NativeRegionTwoFamily

/-- The maximum-principle bounds for the actual conformal factor, promoted
to pointwise bounds by the existing full-support argument. -/
theorem conformal_bounds (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {x y : Fin 3 → ℝ} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    (m : MemberCover G x y hS hs) (p : Space) :
    1 ≤ Real.exp (2 * m.phi p) ∧ Real.exp (2 * m.phi p) ≤ (1 - Statement.k G x y ^ 2)⁻¹ ∧
      1 - Surface.w G x y p ≤ Surface.density m p ∧
      Surface.density m p ≤ (1 - Statement.k G x y ^ 2)⁻¹ := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  let k := Statement.k G x y
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hk1 : k < 1 := (Statement.k_le_bound G hS x y).trans_lt hs
  have hc : 0 < 1 - k ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]
  obtain ⟨_, _, hRange⟩ := LocalMaximalityCurvePhiUpper.pointwise_range (Surface.localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi hi.2.2.1 G.projection m.prh G.localDiffeo m.smh
    G.pullback m.hgh G.group m.Γh G.disjoint m.hh G.quotient m.eh G.projection_eq m.eph
    m.hhol A m.Ah k hk hk1 1 (by norm_num) hi.2.2.2.1 (Statement.ae_le_k G hS x y)
  obtain ⟨_, _, hExpLower, hExpUpper, hLower⟩ := hRange p
  have hw' : 1 - Surface.w G x y p ≤ 1 := sub_le_self 1 (sq_nonneg _)
  refine ⟨hExpLower, by simpa only [one_div] using hExpUpper, hLower, ?_⟩
  change Real.exp (2 * m.phi p) * (1 - Surface.w G x y p) ≤ _
  exact (mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le).trans
    (by simpa only [mul_one, one_div] using hExpUpper)

end Bolza.KYBall.ConformalBounds
