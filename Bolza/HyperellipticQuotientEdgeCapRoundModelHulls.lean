/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientEdgeCapRoundCapInterior
public import Bolza.PeakTraceLemmasPlanarReturn
import Bolza.PaperSkeleton.MetricPants.PlanarCuffsHulls

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientEdgeCapRoundModelHulls

open Set Metric TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)
open PaperSkeleton.MetricPants.PlanarCuffsHulls (filledHull_eq_closure_of_hole)
open HyperellipticQuotientEdgeCapRoundCapInterior (roundModel)
open PeakTraceLemmasPlanarReturn (closedRoundPant)

/-- The filled hull of the measured outer rim is the measured disk. -/
theorem filledHull_round_rim {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hJ : IsJordanCurve (sphere c r)) : filledHull (sphere c r) = closedBall c r :=
  (filledHull_eq_closure_of_hole hJ (frontier_ball c hr.ne') isOpen_ball isBounded_ball).trans
    (closure_ball c hr.ne')

theorem inside_round_rim {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hJ : IsJordanCurve (sphere c r)) : inside (sphere c r) = ball c r := by
  rw [inside, filledHull_round_rim hr hJ, closedBall_sdiff_sphere]

/-- Read the cap chart as a compact planar pants with the same
numbered holes, using the filled hull of its outer rim. -/
theorem roundModel_eq_closedRoundPant {c : Fin 3 → ℂ} {r : Fin 3 → ℝ} (hr : 0 < r 0)
    (hJ : IsJordanCurve (sphere (c 0) (r 0))) :
    roundModel c r = closedRoundPant (sphere (c 0) (r 0))
      (fun k => c (if k then 2 else 1)) (fun k => r (if k then 2 else 1)) := by
  unfold closedRoundPant
  rw [filledHull_round_rim hr hJ] <;> rfl

end Bolza.HyperellipticQuotientEdgeCapRoundModelHulls
