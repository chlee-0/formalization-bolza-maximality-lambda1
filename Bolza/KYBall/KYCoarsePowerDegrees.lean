/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.R2EOctagonBelyiSide.MarkedStabilizers
import Bolza.R2EOctagonBelyiSide.TriangleCharts

/-! Degrees of the actual coarse power charts at the three marked lifts. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYCoarsePowerDegrees

open scoped UpperHalfPlane
open R2EOctagonBelyiSide.Action (triangleGroup r h r_pow_eight h_pow_two)
open R2EOctagonBelyiSide.Character (q q_halfTurn q_r_order)
open R2EOctagonBelyiSide.Points (center midpoint)
open R2EOctagonBelyiSide.Vertex (vertex product_pow_eight)
open R2EOctagonBelyiSide.MarkedStabilizers (center_stabilizer midpoint_stabilizer vertex_stabilizer)
open R2EOctagonBelyiSide.TriangleCharts (powerChartAt)

private theorem r_order : orderOf r = 8 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one r_pow_eight)
  simpa only [q_r_order] using orderOf_map_dvd q r

private theorem h_order : orderOf h = 2 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h_pow_two)
  have hq : orderOf (q h) = 2 := by
    rw [q_halfTurn, orderOf_pow' _ (by decide : (4 : ℕ) ≠ 0), q_r_order]
    decide
  simpa only [hq] using orderOf_map_dvd q h

private theorem rh_order : orderOf (r * h) = 8 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one product_pow_eight)
  have hq : q (r * h) = (q r) ^ 5 := by
    rw [map_mul, q_halfTurn]
    exact (pow_succ' (q r) 4).symm
  have hqOrder : orderOf (q (r * h)) = 8 := by
    rw [hq, orderOf_pow' _ (by decide : (5 : ℕ) ≠ 0), q_r_order]
    decide
  simpa only [hqOrder] using orderOf_map_dvd q (r * h)

theorem center_degree : (powerChartAt center).degree = 8 := by
  rw [← (powerChartAt center).stabilizer_card, center_stabilizer, Nat.card_zpowers, r_order]

theorem midpoint_degree : (powerChartAt midpoint).degree = 2 := by
  rw [← (powerChartAt midpoint).stabilizer_card, midpoint_stabilizer, Nat.card_zpowers, h_order]

theorem vertex_degree : (powerChartAt vertex).degree = 8 := by
  rw [← (powerChartAt vertex).stabilizer_card, vertex_stabilizer, Nat.card_zpowers, rh_order]

end Bolza.KYBall.KYCoarsePowerDegrees

#print axioms Bolza.KYBall.KYCoarsePowerDegrees.center_degree
#print axioms Bolza.KYBall.KYCoarsePowerDegrees.midpoint_degree
#print axioms Bolza.KYBall.KYCoarsePowerDegrees.vertex_degree
