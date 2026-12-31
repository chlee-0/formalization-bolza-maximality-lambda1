/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCoreRadius
public import Bolza.CutMeshPlanarNormalCapGauge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCoreCapMap

open Set Topology Filter
open CutMeshPlanarNormalCoreRadius CutMeshPlanarNormalCapGauge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem core_lt_bodyRadius (U S : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier) {x : V} (hx : x ≠ 0) :
    q < bodyRadius U S x := by
  have hd : direction U x ≠ 0 := by
    intro h
    have hu := gauge_direction U hx
    rw [h, gauge_zero] at hu
    exact zero_ne_one hu
  have hcore : q • direction U x ∈ interior S.carrier := by
    apply hS
    rw [gauge_smul_of_nonneg hq.le, gauge_direction U hx, smul_eq_mul, mul_one]
  change q < (gauge S.carrier (direction U x))⁻¹
  rw [← one_div, lt_div_iff₀ (gauge_pos_of_ne S hd)]
  have h := (gauge_lt_one_iff_mem_interior S.convex S.zero_nhds).mpr hcore
  rwa [gauge_smul_of_nonneg hq.le, smul_eq_mul] at h

/-- The radial map fixes the indicated gauge ball while changing the
frontier of the surrounding cap. -/
def coreCapMap (U S T : CenteredBody V) (q : ℝ) (x : V) : V :=
  coreRadiusMap q (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) • direction U x

@[simp] theorem coreCapMap_zero (U S T : CenteredBody V) (q : ℝ) : coreCapMap U S T q 0 = 0 := by
  simp [coreCapMap, direction]

theorem coreCapMap_fix (U S T : CenteredBody V) {q : ℝ} {x : V} (hx : gauge U.carrier x ≤ q) :
    coreCapMap U S T q x = x := by
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  · rw [coreCapMap, coreRadiusMap_below hx]
    exact radius_smul_direction U hn

private theorem coreCapRadius_pos (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    {x : V} (hx : x ≠ 0) :
    0 < coreRadiusMap q (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) :=
  coreRadiusMap_pos hq (core_lt_bodyRadius U S hq hS hx) (core_lt_bodyRadius U T hq hT hx)
    (gauge_pos_of_ne U hx)

private theorem coreCapMap_gauge (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    {x : V} (hx : x ≠ 0) :
    gauge U.carrier (coreCapMap U S T q x) =
      coreRadiusMap q (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) := by
  rw [coreCapMap, gauge_smul_of_nonneg (coreCapRadius_pos U S T hq hS hT hx).le,
    gauge_direction U hx, smul_eq_mul, mul_one]

private theorem coreCapMap_direction (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    {x : V} (hx : x ≠ 0) :
    direction U (coreCapMap U S T q x) = direction U x :=
  direction_smul_unit U (gauge_direction U hx) (coreCapRadius_pos U S T hq hS hT hx)

private theorem coreCapMap_bodyRadius (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    (A : CenteredBody V) {x : V} (hx : x ≠ 0) :
    bodyRadius U A (coreCapMap U S T q x) = bodyRadius U A x :=
  congrArg (fun y : V => (gauge A.carrier y)⁻¹) (coreCapMap_direction U S T hq hS hT hx)

theorem coreCapMap_reverse (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    (x : V) : coreCapMap U T S q (coreCapMap U S T q x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · change coreRadiusMap q (bodyRadius U T (coreCapMap U S T q x))
      (bodyRadius U S (coreCapMap U S T q x)) (gauge U.carrier (coreCapMap U S T q x)) •
        direction U (coreCapMap U S T q x) = x
    rw [coreCapMap_bodyRadius U S T hq hS hT T hx, coreCapMap_bodyRadius U S T hq hS hT S hx,
      coreCapMap_gauge U S T hq hS hT hx, coreCapMap_direction U S T hq hS hT hx,
      coreRadiusMap_reverse (core_lt_bodyRadius U S hq hS hx) (core_lt_bodyRadius U T hq hT hx)]
    exact radius_smul_direction U hx

theorem coreCapMap_continuous (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier) : Continuous (coreCapMap U S T q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have he : {y : V | gauge U.carrier y < q} ∈ nhds 0 :=
      (isOpen_lt (continuous_gauge U.convex U.zero_nhds) continuous_const).mem_nhds
        (by simpa only [mem_setOf_eq, gauge_zero] using hq)
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact coreCapMap_fix U S T (show gauge U.carrier y < q from hy).le
  · apply (coreRadiusMap_continuousAt q (bodyRadius_continuousAt U S hx)
      (bodyRadius_continuousAt U T hx) (continuous_gauge U.convex U.zero_nhds).continuousAt
      (core_lt_bodyRadius U S hq hS hx)).smul (direction_continuousAt U hx)

theorem coreCapMap_mem_iff (U S T : CenteredBody V) {q : ℝ} (hq : 0 < q)
    (hS : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior S.carrier)
    (hT : ∀ y : V, gauge U.carrier y ≤ q → y ∈ interior T.carrier)
    (x : V) : coreCapMap U S T q x ∈ T.carrier ↔ x ∈ S.carrier := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [coreCapMap_zero]
    exact ⟨fun _ => mem_of_mem_nhds S.zero_nhds, fun _ => mem_of_mem_nhds T.zero_nhds⟩
  · have hn : coreCapMap U S T q x ≠ 0 := by
      intro h
      have hg := coreCapMap_gauge U S T hq hS hT hx
      rw [h, gauge_zero] at hg
      exact (coreCapRadius_pos U S T hq hS hT hx).ne' hg.symm
    rw [← gauge_le_bodyRadius_iff U T hn, ← gauge_le_bodyRadius_iff U S hx,
      coreCapMap_gauge U S T hq hS hT hx, coreCapMap_bodyRadius U S T hq hS hT T hx]
    exact coreRadiusMap_le_iff (core_lt_bodyRadius U S hq hS hx) (core_lt_bodyRadius U T hq hT hx)

end Bolza.CutMeshPlanarNormalCoreCapMap
