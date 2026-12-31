/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponse
import Bolza.KYBall.AreaNormalizationMember

noncomputable section

namespace Bolza.KYBall.JoinAreaBudget

open WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped BigOperators

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
variable {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
variable {m : MemberCover G x y hS hs}

/-- K6 on the literal member. The two area identities use the same cover and density. -/
theorem area_response (forms : Surface.Forms A m) (P : Inputs.Frame G A)
    (inp : Inputs.Bounds P) {t : ℝ} (ht : 0 < t) (htop : t ≤ 3 / 10)
    (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    Budgets.AreaResponse m A t := by
  have hbase := AreaNormalizationReference.reference_area G A hS
  have harea := AreaNormalizationMember.member_area_of_reference m hbase
  have hrad' : (∑ i : Fin 3, (x i ^ 2 + y i ^ 2)) = t ^ 2 := by
    simpa only [Finset.sum_add_distrib, TraceQuadSlot.sq] using hrad
  exact AreaResponse.area_response forms P inp ht (by linarith only [htop]) hrad' hbase harea

end Bolza.KYBall.JoinAreaBudget
