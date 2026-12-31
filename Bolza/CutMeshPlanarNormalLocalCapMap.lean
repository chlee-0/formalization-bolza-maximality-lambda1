/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCapGauge
public import Bolza.CutMeshPlanarNormalCapRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalLocalCapMap

open Set Topology Filter
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalCapRadius

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Change the position of the cap along each ray within the support. -/
def localCapMap (U S T : CenteredBody V) (x : V) : V :=
  radiusMap (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) • direction U x

@[simp] theorem localCapMap_zero (U S T : CenteredBody V) : localCapMap U S T 0 = 0 := by
  simp [localCapMap, direction]

private theorem localCapMap_radius_pos (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    (hT : T.carrier ⊆ interior U.carrier) {x : V} (hx : x ≠ 0) :
    0 < radiusMap (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) :=
  radiusMap_pos (bodyRadius_pos U S hx) (bodyRadius_lt_one U S hS hx)
    (bodyRadius_pos U T hx) (bodyRadius_lt_one U T hT hx) (gauge_pos_of_ne U hx)

private theorem gauge_localCapMap (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    (hT : T.carrier ⊆ interior U.carrier) {x : V} (hx : x ≠ 0) :
    gauge U.carrier (localCapMap U S T x) =
      radiusMap (bodyRadius U S x) (bodyRadius U T x) (gauge U.carrier x) := by
  rw [localCapMap, gauge_smul_of_nonneg (localCapMap_radius_pos U S T hS hT hx).le,
    gauge_direction U hx, smul_eq_mul, mul_one]

private theorem direction_localCapMap (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    (hT : T.carrier ⊆ interior U.carrier) {x : V} (hx : x ≠ 0) :
    direction U (localCapMap U S T x) = direction U x :=
  direction_smul_unit U (gauge_direction U hx) (localCapMap_radius_pos U S T hS hT hx)

private theorem bodyRadius_localCapMap (U S T A : CenteredBody V)
    (hS : S.carrier ⊆ interior U.carrier) (hT : T.carrier ⊆ interior U.carrier)
    {x : V} (hx : x ≠ 0) : bodyRadius U A (localCapMap U S T x) = bodyRadius U A x :=
  congrArg (fun u : V => (gauge A.carrier u)⁻¹) (direction_localCapMap U S T hS hT hx)

theorem localCapMap_reverse (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    (hT : T.carrier ⊆ interior U.carrier) (x : V) :
    localCapMap U T S (localCapMap U S T x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hd := direction_localCapMap U S T hS hT hx
    have hr := gauge_localCapMap U S T hS hT hx
    have hs := bodyRadius_localCapMap U S T S hS hT hx
    have ht := bodyRadius_localCapMap U S T T hS hT hx
    change radiusMap (bodyRadius U T (localCapMap U S T x)) (bodyRadius U S (localCapMap U S T x))
      (gauge U.carrier (localCapMap U S T x)) • direction U (localCapMap U S T x) = x
    rw [hs, ht, hr, hd, radiusMap_reverse (bodyRadius_pos U S hx) (bodyRadius_lt_one U S hS hx)
      (bodyRadius_pos U T hx) (bodyRadius_lt_one U T hT hx)]
    exact radius_smul_direction U hx

theorem localCapMap_eq_rescale (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    {x : V} (hx : x ∈ S.carrier) : localCapMap U S T x = gaugeRescale S.carrier T.carrier x := by
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  · have hU := gauge_pos_of_ne U hn
    have hSrc := gauge_pos_of_ne S hn
    have hDst := gauge_pos_of_ne T hn
    rw [localCapMap, radiusMap_inner (bodyRadius_lt_one U S hS hn).le
      ((gauge_le_bodyRadius_iff U S hn).mpr hx), direction, smul_smul, gaugeRescale_def,
      bodyRadius_eq_ratio U S hn, bodyRadius_eq_ratio U T hn]
    apply congrArg (fun r : ℝ => r • x)
    field_simp [hU.ne', hSrc.ne', hDst.ne'] <;> ring

theorem localCapMap_continuous (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier) :
    Continuous (localCapMap U S T) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · apply (continuous_gaugeRescale S.convex S.zero_nhds T.convex T.zero_nhds T.bounded).continuousAt.congr_of_eventuallyEq
    filter_upwards [S.zero_nhds] with y hy
    exact localCapMap_eq_rescale U S T hS hy
  · apply (radiusMap_continuousAt (bodyRadius_continuousAt U S hx) (bodyRadius_continuousAt U T hx)
      (continuous_gauge U.convex U.zero_nhds).continuousAt (bodyRadius_pos U S hx).ne'
      (bodyRadius_lt_one U S hS hx)).smul (direction_continuousAt U hx)

theorem localCapMap_fix (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    {x : V} (hx : x ∉ interior U.carrier) : localCapMap U S T x = x := by
  have hn : x ≠ 0 := by
    intro h
    apply hx
    rw [h]
    exact mem_interior_iff_mem_nhds.mpr U.zero_nhds
  have hr : 1 ≤ gauge U.carrier x :=
    le_of_not_gt (fun h => hx ((gauge_lt_one_iff_mem_interior U.convex U.zero_nhds).mp h))
  rw [localCapMap, radiusMap_outer (bodyRadius_pos U S hn).ne' (bodyRadius_lt_one U S hS hn) hr]
  exact radius_smul_direction U hn

theorem localCapMap_mem_iff (U S T : CenteredBody V) (hS : S.carrier ⊆ interior U.carrier)
    (hT : T.carrier ⊆ interior U.carrier) (x : V) :
    localCapMap U S T x ∈ T.carrier ↔ x ∈ S.carrier := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [localCapMap_zero]
    exact ⟨fun _ => mem_of_mem_nhds S.zero_nhds, fun _ => mem_of_mem_nhds T.zero_nhds⟩
  · have hne : localCapMap U S T x ≠ 0 := by
      intro h
      have hg := gauge_localCapMap U S T hS hT hx
      rw [h, gauge_zero] at hg
      exact (localCapMap_radius_pos U S T hS hT hx).ne' hg.symm
    have hb := bodyRadius_localCapMap U S T T hS hT hx
    rw [← gauge_le_bodyRadius_iff U T hne, ← gauge_le_bodyRadius_iff U S hx,
      gauge_localCapMap U S T hS hT hx, hb]
    exact radiusMap_le_iff (bodyRadius_pos U S hx) (bodyRadius_lt_one U S hS hx)
      (bodyRadius_pos U T hx) (bodyRadius_lt_one U T hT hx)

end Bolza.CutMeshPlanarNormalLocalCapMap
