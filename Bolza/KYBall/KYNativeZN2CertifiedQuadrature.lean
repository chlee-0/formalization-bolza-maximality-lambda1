/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZN2Quadrature
import Bolza.KYBall.KYNativeZNineFieldAnalytic

/-! Combine the actual field-row continuation with the checked frontier bounds
and the exact tensor rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZN2CertifiedQuadrature

open Set
open ThinPartFermi (Plane)
open Bolza.Ac0060KyNineIntegrands (n2)
open KYNativeZQuadrature (sliceError)
open KYNativeZSliceArithmetic (qBudget tBudget)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreRoots (nodes)
open ThinPartVertexLegendreQuadrature (weight)

theorem tensor_error {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12)) :
    let f := fun p : Plane => n2 c p.1 p.2
    |tensorIntegral f 0 1 0 1 - tensorRule f 0 1 0 1 23 11
      (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11))| ≤
      sliceError 23 2 (qBudget 2 : ℝ) + sliceError 11 3 (tBudget 2 : ℝ) :=
  KYNativeZN2Quadrature.tensor_error hc
    (fun _ ht => (KYNativeZNineFieldAnalytic.q_value_rows hc ht).1)
    (fun _ hq => (KYNativeZNineFieldAnalytic.t_value_rows hc hq).1)

end Bolza.KYBall.KYNativeZN2CertifiedQuadrature

#print axioms Bolza.KYBall.KYNativeZN2CertifiedQuadrature.tensor_error
