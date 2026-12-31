/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZQuadrature
import Bolza.ThinPartVertexLegendreRoots

/-! Supply the exact rules for the two slices from the ordinary Legendre
polynomial. Runtime node and weight enclosures are separate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZLegendre

open Set
open KYNativeZQuadrature (Rule Slice sliceError square_error)
open ThinPartVertexGaussTensor (tensorIntegral tensorRule)
open ThinPartVertexLegendreQuadrature (reflection weight)
open ThinPartVertexLegendreRoots (nodes nodes_mem nodes_injective nodes_root ordinary_rule)

/-- All analytic-rule premises hold for the actual n-point Gauss rule. -/
def gauss (n : ℕ) (hn : 2 ≤ n) : Rule n := by
  let h := ordinary_rule n (by omega)
  exact {
    nodes := nodes n
    weights := weight n (nodes n)
    nodes_mem := nodes_mem n
    weights_nonneg := fun i => (h.1 i).le
    weights_sum := h.2.1
    reflection := reflection n (nodes n) (nodes_injective n) (nodes_root n)
    node_reflection := h.2.2.1
    weight_reflection := h.2.2.2.1
    two_le := hn
    exact_even := h.2.2.2.2 }

/-- The anisotropic rule at the proposed orders, with the two physical
slice bounds still explicit. -/
theorem gauss_23_11 (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {Mq Mt : ℝ} (hMq : 0 ≤ Mq) (hMt : 0 ≤ Mt)
    (Sq : ∀ t ∈ Icc (0 : ℝ) 1, Slice (fun q => f (q, t)) 2 Mq)
    (St : ∀ q ∈ Icc (0 : ℝ) 1, Slice (fun t => f (q, t)) (7 / 2) Mt) :
    |tensorIntegral f 0 1 0 1 -
      tensorRule f 0 1 0 1 23 11 (nodes 23) (weight 23 (nodes 23)) (nodes 11) (weight 11 (nodes 11))|
      ≤ sliceError 23 2 Mq + sliceError 11 (7 / 2) Mt := by
  exact square_error f hf (gauss 23 (by decide)) (gauss 11 (by decide))
    (by norm_num) (by norm_num) hMq hMt Sq St

end Bolza.KYBall.KYNativeZLegendre

#print axioms Bolza.KYBall.KYNativeZLegendre.gauss
#print axioms Bolza.KYBall.KYNativeZLegendre.gauss_23_11
