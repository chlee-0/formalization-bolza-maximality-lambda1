/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

open Set Convexity CutMeshCellRealization Function

private theorem edge_ext {x y : EdgeDomain} (h : x.weights 1 = y.weights 1) : x = y := by
  apply StdSimplex.ext
  ext j
  fin_cases j
  · change x.weights 0 = y.weights 0
    linarith only [x.total_fin_two, y.total_fin_two, h]
  · exact h

private def coord (x : EdgeDomain) : unitInterval :=
  ⟨x.weights 1, x.weights_nonneg 1, x.weights_apply_le_one 1⟩

private theorem coord_injective : Injective coord :=
  fun _ _ h => edge_ext (congrArg Subtype.val h)

private theorem coord_surjective : Surjective coord := by
  intro t
  let x : EdgeDomain := StdSimplex.duple 0 1
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
  refine ⟨x, Subtype.ext ?_⟩
  change x.weights 1 = t.val
  simp [x, StdSimplex.duple, Finsupp.single_apply]

/-- The second barycentric coordinate identifies the standard edge with
the closed real unit interval. -/
@[no_expose] def edgeInterval : EdgeDomain ≃ₜ unitInterval := by
  have hc : Continuous coord :=
    (StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 2)).subtype_mk _
  exact (Equiv.ofBijective coord ⟨coord_injective, coord_surjective⟩).toHomeomorphOfContinuousClosed
    hc hc.isClosedMap

theorem edgeInterval_val (x : EdgeDomain) : (edgeInterval x).val = x.weights 1 := by
  rfl

theorem edgeInterval_single_zero : edgeInterval (StdSimplex.single 0) = 0 := by
  apply Subtype.ext
  rw [edgeInterval_val]
  simp [Finsupp.single_apply]

theorem edgeInterval_single_one : edgeInterval (StdSimplex.single 1) = 1 := by
  apply Subtype.ext
  rw [edgeInterval_val]
  simp [Finsupp.single_apply]

theorem edge_positive_or_vertex (x : EdgeDomain) :
    x ∈ positiveWeights ∨ ∃ j : Fin 2, x = StdSimplex.single j := by
  by_cases hx : x ∈ positiveWeights
  · exact Or.inl hx
  right
  change ¬ ∀ j, 0 < x.weights j at hx
  obtain ⟨j, hj⟩ := not_forall.mp hx
  have hw : x.weights j = 0 := le_antisymm (le_of_not_gt hj) (x.weights_nonneg j)
  fin_cases j
  · change x.weights 0 = 0 at hw
    refine ⟨1, edge_ext ?_⟩
    simp only [StdSimplex.weights_single, Finsupp.single_eq_same]
    linarith only [x.total_fin_two, hw]
  · change x.weights 1 = 0 at hw
    refine ⟨0, edge_ext ?_⟩
    simpa [Finsupp.single_apply] using hw

private theorem interval_endpoint (E : unitInterval ≃ₜ unitInterval) :
    (E 0 = 0 ∧ E 1 = 1) ∨ (E 0 = 1 ∧ E 1 = 0) := by
  rcases E.continuous.strictMono_of_inj_boundedOrder' E.injective with h | h
  · left
    obtain ⟨a, ha⟩ := E.surjective 0
    obtain ⟨b, hb⟩ := E.surjective 1
    have hlo : E 0 ≤ E a := h.monotone (show (0 : unitInterval) ≤ a from a.property.1)
    have hhi : E b ≤ E 1 := h.monotone (show b ≤ (1 : unitInterval) from b.property.2)
    exact ⟨le_antisymm (hlo.trans_eq ha) (E 0).property.1,
      le_antisymm (E 1).property.2 (hb ▸ hhi)⟩
  · right
    obtain ⟨a, ha⟩ := E.surjective 0
    obtain ⟨b, hb⟩ := E.surjective 1
    have hlo : E 1 ≤ E a := h.antitone (show a ≤ (1 : unitInterval) from a.property.2)
    have hhi : E b ≤ E 0 := h.antitone (show (0 : unitInterval) ≤ b from b.property.1)
    exact ⟨le_antisymm (E 0).property.2 (hb ▸ hhi),
      le_antisymm (hlo.trans_eq ha) (E 1).property.1⟩

/-- Edge reparameterizations preserve the endpoint set, with either order. -/
theorem edge_homeomorph_vertex (E : EdgeDomain ≃ₜ EdgeDomain) (j : Fin 2) :
    ∃ k : Fin 2, E (StdSimplex.single j) = StdSimplex.single k := by
  let F := edgeInterval.symm.trans (E.trans edgeInterval)
  have h (i : Fin 2) : F (edgeInterval (StdSimplex.single i)) =
      edgeInterval (E (StdSimplex.single i)) := by
    change edgeInterval (E (edgeInterval.symm (edgeInterval (StdSimplex.single i)))) = _
    rw [edgeInterval.symm_apply_apply]
  rcases interval_endpoint F with hF | hF
  · refine ⟨j, edgeInterval.injective ?_⟩
    rw [← h]
    fin_cases j
    · change F (edgeInterval (StdSimplex.single 0)) = edgeInterval (StdSimplex.single 0)
      rw [edgeInterval_single_zero, hF.1]
    · change F (edgeInterval (StdSimplex.single 1)) = edgeInterval (StdSimplex.single 1)
      rw [edgeInterval_single_one, hF.2]
  · fin_cases j
    · refine ⟨1, edgeInterval.injective ?_⟩
      change edgeInterval (E (StdSimplex.single 0)) = edgeInterval (StdSimplex.single 1)
      rw [← h, edgeInterval_single_zero, edgeInterval_single_one, hF.1]
    · refine ⟨0, edgeInterval.injective ?_⟩
      change edgeInterval (E (StdSimplex.single 1)) = edgeInterval (StdSimplex.single 0)
      rw [← h, edgeInterval_single_one, edgeInterval_single_zero, hF.2]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
