/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Bolza.KYBall.KYCoarsePotential
import Bolza.KYBall.KYCoarsePoleValues
import Bolza.KYBall.KYSchwarzianDiskBranch
import Bolza.KYBall.KYCoarseBranchSchwarzian
import Bolza.KYBall.KYRegularVertexPotential

/-! A normalized coarse branch potential pulls back to the actual
order-eight disk readout once its coarse projection law is known. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarseSchwarzianPullback

open Filter Set Topology
open scoped UpperHalfPlane ComplexConjugate
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.Action (pTriangle)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open ThinPartCayleySchwarz (fromDisk)
open KYRatioSchwarzian (schwarzian)
open KYCoarsePotential (potential potential_of_branch)
open KYCoarsePoleValues (model)
open private schwarzian_congr from Bolza.KYBall.KYCoarseBranchSchwarzian

set_option maxHeartbeats 650000 in
/-- The checked order-eight pullback on a disk-coordinate germ over the
actual ordinary coarse map. The coarse affine formula is an explicit input
for the inverse branches of the same normalization. -/
theorem disk_of_coarse_formula (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (b : ℍ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (h₁ : 1 - z ^ 8 ≠ 0)
    (hf : AnalyticAt ℂ f z) (hf' : deriv f z ≠ 0) (hDisk : ‖f z‖ < 1)
    (hProj : (fun w => N.map (pTriangle (fromDisk b (f w)))) =ᶠ[𝓝 z]
      (fun w => ((w ^ 8 : ℂ) : OnePoint ℂ)))
    (hCoarse : potential N (z ^ 8) = model (z ^ 8)) :
    schwarzian f z = 24 * z ^ 6 / (1 - z ^ 8) ^ 2 := by
  let P (w : ℂ) := w ^ 8
  have hOrd : P z ∈ KYCoarsePotential.ordinary := by
    have hP0 : P z ≠ 0 := pow_ne_zero _ hz
    have hP1 : P z ≠ 1 := (sub_ne_zero.mp h₁).symm
    simp [KYCoarsePotential.ordinary, branchValues, hP0, hP1, OnePoint.coe_ne_infty]
  have hPa : AnalyticAt ℂ P z := analyticAt_id.pow 8
  have hPd : HasDerivAt P (8 * z ^ 7) z := by
    convert (hasDerivAt_id z).pow 8 using 1 <;> first | rfl | norm_num
  have hP' : deriv P z ≠ 0 := by
    rw [hPd.deriv]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  let B := hPa.hasStrictDerivAt.localInverse _ _ _ hP'
  have hBa : AnalyticAt ℂ B (P z) := hPa.analyticAt_localInverse hP'
  have hBl : ∀ᶠ w in 𝓝 z, B (P w) = w := hPa.hasStrictDerivAt.eventually_left_inverse hP'
  have hBr : ∀ᶠ w in 𝓝 (P z), P (B w) = w := hPa.hasStrictDerivAt.eventually_right_inverse hP'
  have hB0 : B (P z) = z := hBl.self_of_nhds
  let g := f ∘ B
  have hNear : g ∘ P =ᶠ[𝓝 z] f := by
    filter_upwards [hBl] with w hw
    change f (B (P w)) = f w
    rw [hw]
  have hfa : AnalyticAt ℂ f (B (P z)) := by rw [hB0]; exact hf
  have hga : AnalyticAt ℂ g (P z) := hfa.comp hBa
  have hgd : deriv g (P z) ≠ 0 := by
    intro hg
    have hD := (hga.differentiableAt.hasDerivAt.comp z hPa.differentiableAt.hasDerivAt)
    rw [← hNear.deriv_eq, hD.deriv, hg, zero_mul] at hf'
    exact hf' rfl
  have hDiskG : ‖g (P z)‖ < 1 := by
    change ‖f (B (P z))‖ < 1
    rwa [hB0]
  obtain ⟨hLa, hLd, hLS⟩ := KYSchwarzianDiskBranch.fromDisk_branch b hga hgd hDiskG
  have hB : Tendsto B (𝓝 (P z)) (𝓝 z) := by
    simpa only [hB0] using hBa.continuousAt.tendsto
  have hgb : (fun w => N.map (pTriangle (fromDisk b (g w)))) =ᶠ[𝓝 (P z)]
      fun w => (w : OnePoint ℂ) := by
    filter_upwards [hProj.comp_tendsto hB, hBr] with w hw hbw
    change N.map (pTriangle (fromDisk b (g w))) = ((P (B w) : ℂ) : OnePoint ℂ) at hw
    rwa [hbw] at hw
  have hAtP : schwarzian g (P z) = model (P z) :=
    hLS.symm.trans ((potential_of_branch G F hOrd hLa hLd hgb).symm.trans hCoarse)
  have hC : schwarzian g (z ^ 8) =
      (63 / 128 : ℂ) / (z ^ 8) ^ 2 + 3 / (8 * z ^ 8 * (1 - z ^ 8) ^ 2) := by
    change schwarzian g (z ^ 8) = model (z ^ 8) at hAtP
    rw [hAtP]
    unfold model
    field_simp [hz, h₁] <;> ring
  exact (schwarzian_congr hNear).symm.trans
    (KYRegularVertexPotential.ramified_schwarzian hz h₁ hga hgd hC)

end Bolza.KYBall.KYCoarseSchwarzianPullback

#print axioms Bolza.KYBall.KYCoarseSchwarzianPullback.disk_of_coarse_formula
