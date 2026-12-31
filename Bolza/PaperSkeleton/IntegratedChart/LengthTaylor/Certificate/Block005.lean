/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Block
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005.Trapezoid0
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005.Trapezoid1
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005.Trapezoid2
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005.Triangle
-- Block 005 of the order-23 length certificate.
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
/-- **Row `q` of one block in reduced form, for all half-lengths of the block.** The premises `hT`, `hG` say that the integer tables enclose the real nodes and Bolza values. -/
theorem block_q {ξ l : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) (hl : ∀ i, Ne (![c 0, c 0, c 5] i) rd (ξ i) (l i)) (l0 : ∀ i, |l i| ≤ 4) {tR gR} (hT : TabOk tT tR) (hG : List.Forall₂ (List.Forall₂ Nd.ok) gT gR) :
    total l tR gR ≤ (qv ξ q005 - ((1099513 - jB : ℤ) : ℝ)) / 2 ^ 40 :=
  block_ok hξ (c := ![c 0, c 0, c 5]) hl l0 hT hG hpre ⟨R0, hR0, .cons h0_0 (.cons h0_1 (.cons h0_2 (.cons h0_3 (.cons h0_4 (.cons h0_5 (.cons h0_6 (.cons h0_7 (.cons h0_8 (.cons h0_9 (.cons h0_10 (.cons h0_11 (.cons h0_12 (.cons h0_13 (.cons h0_14 (.cons h0_15 (.cons h0_16 (.cons h0_17 (.cons h0_18 (.cons h0_19 (.cons h0_20 (.cons h0_21 (.cons h0_22 (.nil)))))))))))))))))))))))⟩ ⟨R1, hR1, .cons h1_0 (.cons h1_1 (.cons h1_2 (.cons h1_3 (.cons h1_4 (.cons h1_5 (.cons h1_6 (.cons h1_7 (.cons h1_8 (.cons h1_9 (.cons h1_10 (.cons h1_11 (.cons h1_12 (.cons h1_13 (.cons h1_14 (.cons h1_15 (.cons h1_16 (.cons h1_17 (.cons h1_18 (.cons h1_19 (.cons h1_20 (.cons h1_21 (.cons h1_22 (.nil)))))))))))))))))))))))⟩ ⟨R2, hR2, .cons h2_0 (.cons h2_1 (.cons h2_2 (.cons h2_3 (.cons h2_4 (.cons h2_5 (.cons h2_6 (.cons h2_7 (.cons h2_8 (.cons h2_9 (.cons h2_10 (.cons h2_11 (.cons h2_12 (.cons h2_13 (.cons h2_14 (.cons h2_15 (.cons h2_16 (.cons h2_17 (.cons h2_18 (.cons h2_19 (.cons h2_20 (.cons h2_21 (.cons h2_22 (.nil)))))))))))))))))))))))⟩ ⟨W, X, hg, .cons h3_0 (.cons h3_1 (.cons h3_2 (.cons h3_3 (.cons h3_4 (.cons h3_5 (.cons h3_6 (.cons h3_7 (.cons h3_8 (.cons h3_9 (.cons h3_10 (.cons h3_11 (.cons h3_12 (.cons h3_13 (.cons h3_14 (.cons h3_15 (.cons h3_16 (.cons h3_17 (.cons h3_18 (.cons h3_19 (.cons h3_20 (.cons h3_21 (.cons h3_22 (.nil)))))))))))))))))))))))⟩ hfin
#print axioms block_q
end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block005
