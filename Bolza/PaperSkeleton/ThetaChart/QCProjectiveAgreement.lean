/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYSchwarzianMobius
import Bolza.KYBall.KYSchwarzianUniqueness

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.QCProjectiveAgreement

open Filter Set
open KYBall.KYRatioSchwarzian (schwarzian)
open KYBall.KYSchwarzianMobius (mobius)
open scoped Topology

open private analyticAt_mobius hasDerivAt_mobius from Bolza.KYBall.KYSchwarzianMobius

/-- Equal Schwarzians give one projective change throughout a connected domain.
Cross multiplication allows analytic continuation before excluding poles. -/
theorem eqOn_mobius_of_same_schwarzian {U : Set ℂ} (hU : IsOpen U)
    (hConn : IsPreconnected U) {z : ℂ} (hz : z ∈ U) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hdf : deriv f z ≠ 0) (hdg : deriv g z ≠ 0)
    (hSchwarz : EqOn (schwarzian f) (schwarzian g) U) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      (∀ w ∈ U, c * g w + d ≠ 0) ∧ EqOn f (mobius a b c d ∘ g) U := by
  let m := deriv f z / deriv g z
  let c := (m * deriv (deriv g) z - deriv (deriv f) z) / (2 * m * deriv g z ^ 2)
  let d := 1 - c * g z
  let a := f z * c + m
  let b := f z * d - m * g z
  let D (w : ℂ) := c * g w + d
  let q := mobius a b c d ∘ g
  have hm : m ≠ 0 := div_ne_zero hdf hdg
  have hDet : a * d - b * c = m := by dsimp [a, b, d]; ring
  have hD : D z = 1 := by dsimp [D, d]; ring
  have hDa : AnalyticAt ℂ D z := ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c) z).mul
    (hg z hz)).add analyticAt_const
  have hDz : D z ≠ 0 := hD.trans_ne one_ne_zero
  have hq : AnalyticAt ℂ q z :=
    (analyticAt_mobius a b c d (g z) hDz).comp (hg z hz)
  have hValue : f z = q z := by
    change f z = (a * g z + b) / D z
    rw [hD, div_one]
    dsimp [a, b, d]
    ring
  have hNearD : ∀ᶠ w in 𝓝 z, D w ≠ 0 :=
    hDa.continuousAt.eventually_ne (hD.trans_ne one_ne_zero)
  have hFirst : deriv q =ᶠ[𝓝 z] fun w => m * deriv g w / D w ^ 2 := by
    filter_upwards [hNearD, (hg z hz).eventually_analyticAt] with w hw hgw
    have hq₁ := (hasDerivAt_mobius a b c d (g w) hw).comp w
      hgw.differentiableAt.hasDerivAt
    change HasDerivAt q _ w at hq₁
    rw [hq₁.deriv, hDet]
    exact div_mul_eq_mul_div _ _ _
  have hSlope : deriv f z = deriv q z := by
    rw [hFirst.self_of_nhds]
    change deriv f z = m * deriv g z / D z ^ 2
    rw [hD, one_pow, div_one]
    exact (div_mul_cancel₀ _ hdg).symm
  have hD' : HasDerivAt D (c * deriv g z) z :=
    ((hg z hz).differentiableAt.hasDerivAt.const_mul c).add_const d
  have hSecond : deriv (deriv f) z = deriv (deriv q) z := by
    have hQuot := ((hg z hz).deriv.differentiableAt.hasDerivAt.const_mul m).div
      (hD'.pow 2) (pow_ne_zero _ hDz)
    change HasDerivAt (fun w => m * deriv g w / D w ^ 2) _ z at hQuot
    rw [hFirst.deriv_eq, hQuot.deriv, hD]
    dsimp [c]
    field_simp [hm, hdg] <;> ring
  have hS : schwarzian f =ᶠ[𝓝 z] schwarzian q := by
    filter_upwards [hU.mem_nhds hz, hNearD, (hg z hz).deriv.continuousAt.eventually_ne hdg]
      with w hw hDw hgw
    exact (hSchwarz hw).trans
      (KYBall.KYSchwarzianMobius.postcompose (hg w hw) hgw hDw (hDet.trans_ne hm)).symm
  have hGerm := KYBall.KYSchwarzianUniqueness.eq_of_same_schwarzian
    (hf z hz) hq (hSlope ▸ hdf) hS hValue hSlope hSecond
  have hLeft : AnalyticOnNhd ℂ (fun w => f w * D w) U := fun w hw =>
    (hf w hw).mul ((analyticAt_const.mul (hg w hw)).add analyticAt_const)
  have hRight : AnalyticOnNhd ℂ (fun w => a * g w + b) U := fun w hw =>
    (analyticAt_const.mul (hg w hw)).add analyticAt_const
  have hCross := hLeft.eqOn_of_preconnected_of_eventuallyEq hRight hConn hz (by
    filter_upwards [hGerm, hNearD] with w he hw
    rw [he]
    change (a * g w + b) / D w * D w = a * g w + b
    exact div_mul_cancel₀ _ hw)
  have hDen (w : ℂ) (hw : w ∈ U) : D w ≠ 0 := by
    intro hzero
    have hn : a * g w + b = 0 := by simpa only [hzero, mul_zero] using (hCross hw).symm
    have hd : a * d - b * c = a * D w - c * (a * g w + b) := by dsimp [D]; ring
    exact (hDet.trans_ne hm) (by rw [hd, hzero, hn, mul_zero, mul_zero, sub_zero])
  refine ⟨a, b, c, d, hDet.trans_ne hm, hDen, ?_⟩
  intro w hw
  exact (eq_div_iff (hDen w hw)).2 (hCross hw)

set_option pp.fullNames true in
#print axioms eqOn_mobius_of_same_schwarzian

end Bolza.PaperSkeleton.ThetaChart.QCProjectiveAgreement
