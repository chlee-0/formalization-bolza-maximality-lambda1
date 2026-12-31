/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapGauge

open Set Topology Bornology

/-- The data for a closed convex cap in coordinates centered at an interior point. -/
structure CenteredBody (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  carrier : Set V
  convex : Convex ℝ carrier
  closed : IsClosed carrier
  zero_nhds : carrier ∈ nhds (0 : V)
  bounded : IsVonNBounded ℝ carrier

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem gauge_pos_of_ne (S : CenteredBody V) {x : V} (hx : x ≠ 0) : 0 < gauge S.carrier x :=
  (gauge_pos (absorbent_nhds_zero S.zero_nhds) S.bounded).mpr hx

theorem mem_body_iff_gauge (S : CenteredBody V) (x : V) : x ∈ S.carrier ↔ gauge S.carrier x ≤ 1 := by
  rw [gauge_le_one_iff_mem_closure S.convex S.zero_nhds, S.closed.closure_eq]

/-- The point of the support frontier in the direction of `x`. -/
def direction (U : CenteredBody V) (x : V) : V :=
  (gauge U.carrier x)⁻¹ • x

theorem direction_continuousAt (U : CenteredBody V) {x : V} (hx : x ≠ 0) :
    ContinuousAt (direction U) x :=
  ((continuous_gauge U.convex U.zero_nhds).continuousAt.inv₀ (gauge_pos_of_ne U hx).ne').smul continuousAt_id

theorem gauge_direction (U : CenteredBody V) {x : V} (hx : x ≠ 0) :
    gauge U.carrier (direction U x) = 1 := by
  have h := gauge_pos_of_ne U hx
  rw [direction, gauge_smul_of_nonneg (inv_nonneg.mpr h.le), smul_eq_mul, inv_mul_cancel₀ h.ne']

theorem radius_smul_direction (U : CenteredBody V) {x : V} (hx : x ≠ 0) :
    gauge U.carrier x • direction U x = x := by
  rw [direction, smul_smul, mul_inv_cancel₀ (gauge_pos_of_ne U hx).ne', one_smul]

theorem direction_smul_unit (U : CenteredBody V) {y : V} (hy : gauge U.carrier y = 1)
    {r : ℝ} (hr : 0 < r) : direction U (r • y) = y := by
  rw [direction, gauge_smul_of_nonneg hr.le, hy, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The radius of the nested cap on a ray in units of the support radius. -/
def bodyRadius (U S : CenteredBody V) (x : V) : ℝ :=
  (gauge S.carrier (direction U x))⁻¹

private theorem direction_ne_zero (U : CenteredBody V) {x : V} (hx : x ≠ 0) :
    direction U x ≠ 0 := by
  intro h
  have hh := gauge_direction U hx
  rw [h, gauge_zero] at hh
  exact zero_ne_one hh

theorem bodyRadius_pos (U S : CenteredBody V) {x : V} (hx : x ≠ 0) :
    0 < bodyRadius U S x :=
  inv_pos.mpr (gauge_pos_of_ne S (direction_ne_zero U hx))

theorem bodyRadius_lt_one (U S : CenteredBody V) (hSU : S.carrier ⊆ interior U.carrier)
    {x : V} (hx : x ≠ 0) : bodyRadius U S x < 1 := by
  have h₀ := bodyRadius_pos U S hx
  have hm : bodyRadius U S x • direction U x ∈ S.carrier := by
    apply (mem_body_iff_gauge S _).mpr
    rw [gauge_smul_of_nonneg h₀.le, smul_eq_mul, bodyRadius,
      inv_mul_cancel₀ (gauge_pos_of_ne S (direction_ne_zero U hx)).ne']
  have hlt := (gauge_lt_one_iff_mem_interior U.convex U.zero_nhds).mpr (hSU hm)
  rwa [gauge_smul_of_nonneg h₀.le, gauge_direction U hx, smul_eq_mul, mul_one] at hlt

theorem bodyRadius_continuousAt (U S : CenteredBody V) {x : V} (hx : x ≠ 0) :
    ContinuousAt (bodyRadius U S) x :=
  (((continuous_gauge S.convex S.zero_nhds).continuousAt).comp (direction_continuousAt U hx)).inv₀
    (gauge_pos_of_ne S (direction_ne_zero U hx)).ne'

theorem bodyRadius_eq_ratio (U S : CenteredBody V) {x : V} (hx : x ≠ 0) :
    bodyRadius U S x = gauge U.carrier x / gauge S.carrier x := by
  have hU := gauge_pos_of_ne U hx
  have hS := gauge_pos_of_ne S hx
  rw [bodyRadius, direction, gauge_smul_of_nonneg (inv_nonneg.mpr hU.le), smul_eq_mul]
  field_simp [hU.ne', hS.ne'] <;> ring

theorem gauge_le_bodyRadius_iff (U S : CenteredBody V) {x : V} (hx : x ≠ 0) :
    gauge U.carrier x ≤ bodyRadius U S x ↔ x ∈ S.carrier := by
  have hpos := gauge_pos_of_ne S (direction_ne_zero U hx)
  have hcomp : gauge S.carrier x = gauge U.carrier x * gauge S.carrier (direction U x) := by
    nth_rw 1 [← radius_smul_direction U hx]
    rw [gauge_smul_of_nonneg (gauge_pos_of_ne U hx).le, smul_eq_mul]
  rw [mem_body_iff_gauge, hcomp, bodyRadius, ← one_div]
  exact le_div_iff₀ hpos

end Bolza.CutMeshPlanarNormalCapGauge
