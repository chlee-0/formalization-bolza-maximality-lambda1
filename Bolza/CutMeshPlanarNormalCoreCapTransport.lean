/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCoreCapMap
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCoreCapTransport

open Set Topology Metric Filter Bornology
open CutMeshPlanarNormalCapGauge CutMeshPlanarNormalCoreCapMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

private def centeredBody (S : Set V) (hc : IsCompact S) (hv : Convex ℝ S)
    (h₀ : 0 ∈ interior S) : CenteredBody V :=
  ⟨S, hv, hc.isClosed, mem_interior_iff_mem_nhds.mp h₀,
    NormedSpace.isVonNBounded_of_isBounded ℝ hc.isBounded⟩

private def unitGaugeBody : CenteredBody V :=
  centeredBody (closedBall 0 1) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    ((interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self zero_lt_one))

private theorem unitGauge_eq_norm (x : V) : gauge (unitGaugeBody (V := V)).carrier x = ‖x‖ := by
  change gauge (closedBall (0 : V) 1) x = ‖x‖
  rw [gauge_closedBall zero_le_one, div_one]

/-- Move one compact convex boundary to another while keeping every
point of a common central ball fixed. -/
theorem exists_cap_transport_fixed_ball {S T : Set V} (hcS : IsCompact S) (hcT : IsCompact T)
    (hvS : Convex ℝ S) (hvT : Convex ℝ T) {q : ℝ} (hq : 0 < q)
    (hcore : closedBall (0 : V) q ⊆ interior S ∩ interior T) :
    ∃ H : V ≃ₜ V, H '' S = T ∧ ∀ x ∈ closedBall (0 : V) q, H x = x := by
  let U : CenteredBody V := unitGaugeBody
  have h₀ := hcore (mem_closedBall_self hq.le)
  let S₀ := centeredBody S hcS hvS h₀.1
  let T₀ := centeredBody T hcT hvT h₀.2
  have hS (x : V) (hx : gauge U.carrier x ≤ q) : x ∈ interior S₀.carrier :=
    (hcore (mem_closedBall_zero_iff.mpr (by
      change gauge (unitGaugeBody (V := V)).carrier x ≤ q at hx
      rwa [unitGauge_eq_norm] at hx))).1
  have hT (x : V) (hx : gauge U.carrier x ≤ q) : x ∈ interior T₀.carrier :=
    (hcore (mem_closedBall_zero_iff.mpr (by
      change gauge (unitGaugeBody (V := V)).carrier x ≤ q at hx
      rwa [unitGauge_eq_norm] at hx))).2
  let H : V ≃ₜ V := {
    toFun := coreCapMap U S₀ T₀ q
    invFun := coreCapMap U T₀ S₀ q
    left_inv := coreCapMap_reverse U S₀ T₀ hq hS hT
    right_inv := coreCapMap_reverse U T₀ S₀ hq hT hS
    continuous_toFun := coreCapMap_continuous U S₀ T₀ hq hS
    continuous_invFun := coreCapMap_continuous U T₀ S₀ hq hT }
  have hm (x : V) : H x ∈ T ↔ x ∈ S :=
    coreCapMap_mem_iff U S₀ T₀ hq hS hT x
  refine ⟨H, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hm x).mpr hx
    · intro hz
      exact ⟨H.symm z, (hm _).mp (by rwa [H.apply_symm_apply]), H.apply_symm_apply z⟩
  · intro x hx
    exact coreCapMap_fix U S₀ T₀ (by
      change gauge (unitGaugeBody (V := V)).carrier x ≤ q
      rw [unitGauge_eq_norm]
      exact mem_closedBall_zero_iff.mp hx)

/-- The same transport sends the exterior caps to one another on the
one-point sphere, with the common central ball still fixed. -/
theorem exists_exterior_transport_fixed_ball {S T : Set V} (hcS : IsCompact S) (hcT : IsCompact T)
    (hvS : Convex ℝ S) (hvT : Convex ℝ T) {q : ℝ} (hq : 0 < q)
    (hcore : closedBall (0 : V) q ⊆ interior S ∩ interior T) :
    let P : V → OnePoint V := (↑)
    ∃ H : OnePoint V ≃ₜ OnePoint V, H '' (P '' interior S)ᶜ = (P '' interior T)ᶜ ∧
      ∀ x ∈ closedBall (0 : V) q, H (P x) = P x := by
  obtain ⟨E, hE, hfix⟩ := exists_cap_transport_fixed_ball hcS hcT hvS hvT hq hcore
  refine ⟨E.onePointCongr, ?_, ?_⟩
  · rw [image_compl_eq E.onePointCongr.bijective, image_image]
    change ((((↑) : V → OnePoint V) ∘ E) '' interior S)ᶜ = _
    rw [image_comp, E.image_interior, hE]
  · intro x hx
    exact congrArg ((↑) : V → OnePoint V) (hfix x hx)

end Bolza.CutMeshPlanarNormalCoreCapTransport
