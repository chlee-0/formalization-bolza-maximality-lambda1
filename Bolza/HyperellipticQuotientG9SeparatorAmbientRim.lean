/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSquareRim
public import Bolza.PaperSkeleton.Model
import Mathlib.Topology.Covering.AddCircle
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorAmbientRim

open Set Topology Bolza.PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces
open HyperellipticQuotientG9SeparatorSquareWord HyperellipticQuotientG9SeparatorSquareRim

private theorem circle_surjective : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) := by
  intro θ
  exact ⟨(AddCircle.equivIco (1 : ℝ) 0 θ).val, AddCircle.coe_equivIco⟩

private theorem squareTorus_closed : IsClosed squareTorus :=
  ((isCompact_range near_continuous).isClosed.preimage continuous_fst).union
    ((isCompact_range near_continuous).isClosed.preimage continuous_snd)

variable {X : Surface} {A : Set X.carrier}

/-- A homeomorphism between the compact surface region and the model
preserves membership in the ambient frontier. -/
theorem mem_frontier_iff (E : A ≃ₜ squareTorus) (hA : IsClosed A) (p : A) :
    p.val ∈ frontier A ↔ (E p).val ∈ frontier squareTorus := by
  letI circleCharts : ChartedSpace ℝ UnitAddCircle :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.chartedSpace circle_surjective
  letI torusCharts : ChartedSpace (ℝ × ℝ) (UnitAddCircle × UnitAddCircle) := by
    change ChartedSpace (ModelProd ℝ ℝ) (UnitAddCircle × UnitAddCircle)
    infer_instance
  have hi : ∀ q : A, (E q).val ∈ interior squareTorus ↔ q.val ∈ interior A :=
    E.coe_apply_mem_interior_iff (E := ℝ × ℝ) (F := ℝ × ℝ) rfl
  have h := hi p
  change (p.val ∈ closure A ∧ p.val ∉ interior A) ↔
    ((E p).val ∈ closure squareTorus ∧ (E p).val ∉ interior squareTorus)
  rw [hA.closure_eq, squareTorus_closed.closure_eq]
  exact ⟨fun hp => ⟨(E p).property, fun hi => hp.2 (h.mp hi)⟩,
    fun hp => ⟨p.property, fun hi => hp.2 (h.mpr hi)⟩⟩

/-- The transported rim has range the actual frontier in the supplied
genus-two surface. -/
theorem transported_rim_range (E : A ≃ₜ squareTorus) (hA : IsClosed A) :
    range (fun t => (E.symm (rectangleLoop 0 t)).val) = frontier A := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    change (E.symm (rectangleLoop 0 t)).val ∈ frontier A
    apply (mem_frontier_iff E hA (E.symm (rectangleLoop 0 t))).mpr
    rw [E.apply_symm_apply, ← rectangleLoop_range_frontier]
    exact mem_range_self t
  · intro p hp
    have hpA : p ∈ A := hA.closure_eq ▸ frontier_subset_closure hp
    let q : A := ⟨p, hpA⟩
    have hq : (E q).val ∈ frontier squareTorus := (mem_frontier_iff E hA q).mp hp
    rw [← rectangleLoop_range_frontier] at hq
    obtain ⟨t, ht⟩ := hq
    have he : rectangleLoop 0 t = E q := Subtype.ext ht
    refine ⟨t, ?_⟩
    change (E.symm (rectangleLoop 0 t)).val = q.val
    rw [he, E.symm_apply_apply]

end Bolza.HyperellipticQuotientG9SeparatorAmbientRim
