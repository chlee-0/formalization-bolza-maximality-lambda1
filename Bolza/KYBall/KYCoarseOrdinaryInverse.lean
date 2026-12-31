/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.R2EOctagonBelyiSide.OctagonOrdinaryGerm

/-! A concrete regular inverse of the actual coarse quotient in the affine
sphere chart, using its degree-one chart on the developed cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarseOrdinaryInverse

open Filter Metric Set Topology
open scoped UpperHalfPlane ComplexConjugate ContDiff
open R2EOctagonBelyiSide.Action (pOct pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization betaOct branchValues)
open R2EOctagonBelyiSide.OctagonOrdinaryGerm (degree_one_of_ordinary)
open R2EOctagonBelyiSide.TriangleCharts (powerChartAt)
open R2EOctagonBelyiSide.NormalizedChart
  (inverseCoordinate inverseCoordinate_zero inverseCoordinate_source inverseCoordinate_analytic
    inverseCoordinate_deriv_ne_zero)
open R2EOctagonBelyiSide.PowerDisk (upstairsDisk)
open R2EOctagonBelyiSide.LocalPower (powerCoordinate)
open R2EOctagonBelyiSide.CayleyRotation (toDisk_fromDisk)
open ThinPartCayleySchwarz
  (toDisk fromDisk fromDisk_zero fromDisk_coe fromDisk_analyticAt inverseExpr inverseExpr_analyticAt
    denominator_ne)

/-- The local inverse of the normalized coarse quotient takes values in
the actual developed upper half-plane, with a nonzero complex derivative. -/
theorem exists_branch (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ))
    (hOrd : (m : OnePoint ℂ) ∈ branchValuesᶜ) :
    ∃ g : ℂ → ℍ, g m = z ∧ ContinuousAt g m ∧
      AnalyticAt ℂ (fun w => (g w : ℂ)) m ∧ deriv (fun w => (g w : ℂ)) m ≠ 0 ∧
      (fun w => N.map (pTriangle (g w))) =ᶠ[𝓝 m] (fun w => (w : OnePoint ℂ)) := by
  let P := powerChartAt z
  let B : ℂ → ℂ := inverseCoordinate N z m ∘ (fun w => w - m)
  let g : ℂ → ℍ := fromDisk z ∘ B
  have hzero : B m = 0 := by
    change inverseCoordinate N z m (m - m) = 0
    rw [sub_self, inverseCoordinate_zero N z m hm]
  have hSub : HasDerivAt (fun w : ℂ => w - m) 1 m := (hasDerivAt_id m).sub_const m
  have hA := inverseCoordinate_analytic N z m hm
  have hB : AnalyticAt ℂ B m :=
    hA.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self m)
  have hBd : deriv B m ≠ 0 := by
    have hAt : HasDerivAt (inverseCoordinate N z m) (deriv (inverseCoordinate N z m) 0) (m - m) := by
      rw [sub_self]
      exact hA.differentiableAt.hasDerivAt
    have hComp : HasDerivAt B (deriv (inverseCoordinate N z m) 0 * 1) m :=
      hAt.comp m (h := fun w => w - m) hSub
    rw [hComp.deriv, mul_one]
    exact inverseCoordinate_deriv_ne_zero N z m hm
  have hU : ‖(0 : ℂ)‖ < 1 := by simp
  have hball : ∀ᶠ w in 𝓝 m, B w ∈ ball 0 P.radius :=
    hB.continuousAt.eventually (by rw [hzero]; exact ball_mem_nhds 0 P.radius_pos)
  have hDisc : ContinuousAt (fromDisk z) (B m) := by
    rw [hzero]
    exact (fromDisk_analyticAt z 0 hU).continuousAt
  have hG : ContinuousAt g m := hDisc.comp hB.continuousAt
  have hF : AnalyticAt ℂ (inverseExpr z ∘ B) m :=
    (inverseExpr_analyticAt z 0 hU).analyticAt.comp_of_eq hB hzero
  have hCoe : (fun w => (g w : ℂ)) =ᶠ[𝓝 m] inverseExpr z ∘ B :=
    hball.mono fun w hw => fromDisk_coe z (B w) ((mem_ball_zero_iff.mp hw).trans P.radius_lt_one)
  have hI : HasDerivAt (inverseExpr z) ((z : ℂ) - conj (z : ℂ)) 0 := by
    have hd : HasDerivAt (fun w : ℂ => w) 1 0 := hasDerivAt_id 0
    have hn := (hasDerivAt_const 0 (z : ℂ)).sub (hd.mul_const (conj (z : ℂ)))
    have hs := (hasDerivAt_const 0 (1 : ℂ)).sub hd
    have h := hn.div hs (by simp)
    change HasDerivAt (inverseExpr z) _ 0 at h
    simpa [sub_eq_add_neg, add_comm] using h
  have hId : HasDerivAt (inverseExpr z) ((z : ℂ) - conj (z : ℂ)) (B m) := by rwa [hzero]
  have hD := (hId.comp m hB.differentiableAt.hasDerivAt).congr_of_eventuallyEq hCoe
  have hDeg : P.degree = 1 := degree_one_of_ordinary N z (show betaOct N (pOct z) ∈ branchValuesᶜ by
    change N.map (pTriangle z) ∈ branchValuesᶜ
    rwa [hm])
  refine ⟨g, ?_, hG, hF.congr hCoe.symm, ?_, ?_⟩
  · change fromDisk z (B m) = z
    rw [hzero, fromDisk_zero]
  · rw [hD.deriv]
    exact mul_ne_zero (denominator_ne z z) hBd
  have hSubT : Tendsto (fun w : ℂ => w - m) (𝓝 m) (𝓝 (0 : ℂ)) := by
    simpa only [sub_self] using hSub.continuousAt.tendsto
  have hNear := hSubT.eventually (inverseCoordinate_source N z m hm)
  filter_upwards [hball, hNear] with w hw ht
  have heq : m + (w - m) = w := by ring
  have ht' : N.map.symm (w : OnePoint ℂ) ∈ P.chart.source := by
    change N.map.symm ((m + (w - m) : ℂ) : OnePoint ℂ) ∈ P.chart.source at ht
    rwa [heq] at ht
  have hBw : B w = P.chart (N.map.symm (w : OnePoint ℂ)) := by
    change P.chart (N.map.symm ((m + (w - m) : ℂ) : OnePoint ℂ)) = _
    rw [heq]
  have hU' : ‖B w‖ < 1 := (mem_ball_zero_iff.mp hw).trans P.radius_lt_one
  have hDisk : g w ∈ upstairsDisk z P.radius := by
    change toDisk z (fromDisk z (B w)) ∈ ball 0 P.radius
    rwa [toDisk_fromDisk z hU']
  have hSrc : pTriangle (g w) ∈ P.chart.source := by
    rw [P.source_eq]
    exact ⟨g w, hDisk, rfl⟩
  have hRead : P.chart (pTriangle (g w)) = B w := by
    rw [P.chart_projection _ hDisk, powerCoordinate, hDeg, pow_one]
    exact toDisk_fromDisk z hU'
  have hEq := P.chart.injOn hSrc ht' (hRead.trans hBw)
  change N.map (pTriangle (g w)) = (w : OnePoint ℂ)
  rw [hEq, N.map.apply_symm_apply]

end Bolza.KYBall.KYCoarseOrdinaryInverse

#print axioms Bolza.KYBall.KYCoarseOrdinaryInverse.exists_branch
