/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZN2Frontier
import Bolza.KYBall.KYNativeZDensityContinuity
import Bolza.KYBall.KYNativeZTotalQuadrature
import Bolza.KYBall.KYNativeZRuleBudget

/-! The field norm row is continuous on the closed square and uses the exact tensor rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZN2Quadrature

open Set
open ThinPartFermi (Plane)
open Bolza.Ac0060KyNineIntegrands (n2 n2C)
open KYNativeZChart (disk branch)
open KYInverseSchwarzRows (lowerEuler)
open KYNativeZArea (density)
open KYNativeZDensityContinuity (disk_continuousAt density_continuousOn)
open KYNativeZQuadrature (sliceError)
open KYNativeZSliceArithmetic (qBudget tBudget)
open ThinPartEllipseDomain (ellipse)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)
open private branch_continuous lower_continuous from Bolza.KYBall.KYNativeZDensityContinuity

local notation "unitSquare" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

theorem continuousOn_n2 {c : ℝ} (hc : 3 ≤ c) :
    ContinuousOn (fun p : Plane => n2 c p.1 p.2) unitSquare := by
  let g := fun p : Plane => (96 * density c p.1 p.2) *
    (2 * ((1 - ‖disk c p.1 p.2‖ ^ 2) ^ 2 * ‖lowerEuler (branch p.1 p.2 ^ 4)‖ ^ 4 *
      (1 + ‖branch p.1 p.2‖ ^ 2)) ^ 2) / 3
  have hCont : ContinuousOn g unitSquare := by
    intro p hp
    have hDisk := (disk_continuousAt hc hp).norm.pow 2
    have hE := (lower_continuous hp).norm.pow 4
    have hB : ContinuousAt (fun x : Plane => ‖branch x.1 x.2‖ ^ 2) p :=
      branch_continuous.continuousAt.norm.pow 2
    have hProduct : ContinuousAt (fun x : Plane => (1 - ‖disk c x.1 x.2‖ ^ 2) ^ 2 *
        ‖lowerEuler (branch x.1 x.2 ^ 4)‖ ^ 4 * (1 + ‖branch x.1 x.2‖ ^ 2)) p :=
      (((continuousAt_const.sub hDisk).pow 2).mul hE).mul (continuousAt_const.add hB)
    have hField : ContinuousAt (fun x : Plane => 2 * ((1 - ‖disk c x.1 x.2‖ ^ 2) ^ 2 *
        ‖lowerEuler (branch x.1 x.2 ^ 4)‖ ^ 4 * (1 + ‖branch x.1 x.2‖ ^ 2)) ^ 2) p :=
      continuousAt_const.mul (hProduct.pow 2)
    exact (((continuousWithinAt_const.mul (density_continuousOn hc p hp)).mul
      hField.continuousWithinAt).div_const (3 : ℝ))
  refine hCont.congr ?_
  intro p hp
  have hDisk : ‖disk c p.1 p.2‖ ≤ 1 :=
    (KYNativeZDiskUniform.disk_norm_le hc hp.1 hp.2).trans (by norm_num)
  change n2 c p.1 p.2 = g p
  simp only [n2, g, KYFrobeniusClosedField.closedEta_norm_sum _ _ hDisk]

/-- Both analytic continuations supply a 23-by-11 tensor error with the
verified field row's two boundary constants. -/
theorem tensor_error {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun q => n2C c q t) (ellipse 0 1 2))
    (hT : ∀ q ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun t => n2C c q t) (ellipse 0 1 3)) :
    let f := fun p : Plane => n2 c p.1 p.2
    |tensorIntegral f 0 1 0 1 - tensorRule f 0 1 0 1 23 11
      (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11))| ≤
      sliceError 23 2 (qBudget 2 : ℝ) + sliceError 11 3 (tBudget 2 : ℝ) := by
  have hcLower : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
  exact KYNativeZTotalQuadrature.gauss_23_11_at_three _
    (continuousOn_n2 hcLower) (by norm_num [qBudget]) (by norm_num [tBudget])
    (fun t ht => KYNativeZN2Frontier.q_slice hc ht (hQ t ht))
    (fun q hq => KYNativeZN2Frontier.t_slice hc hq (hT q hq))

end Bolza.KYBall.KYNativeZN2Quadrature

#print axioms Bolza.KYBall.KYNativeZN2Quadrature.continuousOn_n2
#print axioms Bolza.KYBall.KYNativeZN2Quadrature.tensor_error
