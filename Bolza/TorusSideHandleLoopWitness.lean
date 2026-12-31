/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleRelativeMap
public import Bolza.TorusSideHandleMeshCycle

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleLoopWitness

open Set Topology PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open TorusSideHandleCirclePasting TorusSideHandleFaceRamps TorusSideHandleSignedSlots
open TorusSideHandleRelativeMap TorusSideHandlePrimalLabels
open TorusSideHandleEdgePaths TorusSideHandleMeshWalk TorusSideHandleMeshCycle

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private def realUnitPath : Path (0 : ℝ) 1 :=
  ⟨⟨Subtype.val, continuous_subtypeVal⟩, rfl, rfl⟩

private theorem realUnitPath_apply (u : unitInterval) : realUnitPath u = (u : ℝ) := rfl

private theorem degree_one_of_forward_return {x y : Y} (A : Path x y) (B : Path y x)
    (F : C(Y, UnitAddCircle)) (hA : ∀ t : unitInterval, F (A t) = ((t : ℝ) : UnitAddCircle))
    (hB : ∀ t, F (B t) = 0) :
    ∃ Q : C(unitInterval, ℝ), (∀ t, (Q t : UnitAddCircle) = F ((A.trans B) t)) ∧ Q 1 = Q 0 + 1 := by
  let P := realUnitPath.trans (Path.refl (1 : ℝ))
  refine ⟨P.toContinuousMap, ?_, ?_⟩
  · intro t
    change ((P t : ℝ) : UnitAddCircle) = F ((A.trans B) t)
    dsimp only [P]
    rw [Path.trans_apply realUnitPath (Path.refl (1 : ℝ)) t, Path.trans_apply A B t]
    split_ifs
    · rw [realUnitPath_apply]
      exact (hA _).symm
    · exact (AddCircle.coe_period (1 : ℝ)).trans (hB _).symm
  · change P 1 = P 0 + 1
    rw [P.target, P.source, zero_add]

/-- Traverse the chosen edge in its positive direction and return on the
primal labels, where the circle map is constant. The embedded loop has a
real circle lift of displacement one. -/
theorem exists_winding_loop_of_edge_ramp (R : CellRealization K M) (treeEdges : Finset (Fin e))
    {root : Fin v} (T : RootedLabels M.ends root Finset.univ treeEdges) (a : Fin e) (ha : a ∉ treeEdges)
    (F : C(Y, UnitAddCircle)) (hverts : ∀ i, F (R.vertexPoint i) = 0)
    (htree : ∀ d ∈ treeEdges, ∀ s : EdgeDomain, F (R.edgeMap d s) = 0)
    (hramp : ∀ s : EdgeDomain, F (R.edgeMap a s) = edgeRamp 1 s) :
    ∃ (y : Y) (p : Path y y) (Q : C(unitInterval, ℝ)),
      InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      (∀ t, (Q t : UnitAddCircle) = F (p t)) ∧ Q 1 = Q 0 + 1 := by
  let x := R.edgeCorner a 0
  let y := R.edgeCorner a 1
  let A := edgePath R a
  have hA (t : unitInterval) : F (A t) = ((t : ℝ) : UnitAddCircle) := by
    change F (R.edgeMap a (edgeInterval.symm t)) = _
    rw [hramp, edgeRamp, edgeInterval.apply_symm_apply]
    simp
  by_cases hxy : x = y
  · let p := A.cast rfl (congrArg R.vertexPoint hxy)
    refine ⟨R.vertexPoint x, p, realUnitPath.toContinuousMap, ?_, fun t => (hA t).symm, ?_⟩
    · intro s hs t ht he
      have h : A s = A t := he
      rcases edgePath_collision R a h with hst | ⟨_, hst | hst⟩
      · exact hst
      · have ht' : (t : ℝ) < 1 := ht
        rw [hst.2] at ht'
        exact (lt_irrefl (1 : ℝ) ht').elim
      · have hs' : (s : ℝ) < 1 := hs
        rw [hst.1] at hs'
        exact (lt_irrefl (1 : ℝ) hs').elim
    · change (1 : ℝ) = 0 + 1
      rw [zero_add]
  · have hAi : Function.Injective A := by
      intro s t h
      exact (edgePath_collision R a h).elim id fun hs => (hxy hs.1).elim
    have hreach : (primal M.ends treeEdges).Reachable y x :=
      (T.reachable y (Finset.mem_univ y)).symm.trans (T.reachable x (Finset.mem_univ x))
    obtain ⟨B, hB, hp⟩ := exists_embedded_return_of_edge_path R treeEdges ha (R.edgeEnds a)
      hxy A (edgePath_range R a) hAi hreach
    have hBzero (t : unitInterval) : F (B t) = 0 := by
      rcases hB (mem_range_self t) with ⟨i, _, hi⟩ | ⟨d, hd, _, _, _, _, _, hdt⟩
      · exact (congrArg F hi).trans (hverts i)
      · obtain ⟨s, hs⟩ := hdt
        exact (congrArg F hs.symm).trans (htree d hd s)
    obtain ⟨Q, hQ, hdegree⟩ := degree_one_of_forward_return A B F hA hBzero
    exact ⟨R.vertexPoint x, A.trans B, Q, hp, hQ, hdegree⟩

/-- A supplied oriented single-cuff mesh yields exactly the relative
winding witness on the ambient space of the separator. -/
theorem exists_side_winding_witness {X : Surface} {U : Set X.carrier} (S : SingleCuffCore X U)
    (O : SlotOrientation S.mesh) (direction : Fin S.f → ℤ) (hnz : ∀ q, direction q ≠ 0)
    (hdir : ∀ q i, O.sign (q, i) = direction q * attachingDirection (S.realized.edgeParameter q i)) :
    ∃ (y : X.carrier) (p : Path y y) (F : C(X.carrier, UnitAddCircle)) (Q : C(unitInterval, ℝ)),
      range p ⊆ U ∧ InjOn p {t : unitInterval | (t : ℝ) < 1} ∧
      (∀ z ∉ U, F z = 0) ∧ (∀ t, (Q t : UnitAddCircle) = F (p t)) ∧ Q 1 = Q 0 + 1 := by
  obtain ⟨dualEdges, treeEdges, a, F, _, htree, ha, hF, hverts, hallowed, hramp⟩ :=
    exists_relative_circle_map S O direction hnz hdir
  let G : C(↥S.core, UnitAddCircle) := F.comp ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨y, P, Q, hP, hQ, hd⟩ := exists_winding_loop_of_edge_ramp S.realized treeEdges htree a
    (Finset.mem_sdiff.mp ha).2 G hverts hallowed hramp
  let p := P.map continuous_subtypeVal
  have hp_apply (t : unitInterval) : p t = (P t).val := rfl
  refine ⟨y.val, p, F, Q, ?_, ?_, hF, ?_, hd⟩
  · rintro z ⟨t, ht⟩
    rw [← ht, hp_apply]
    exact S.in_side (P t).property
  · intro s hs t ht he
    rw [hp_apply s, hp_apply t] at he
    exact hP hs ht (Subtype.val_injective he)
  · intro t
    rw [hp_apply]
    exact hQ t

end Bolza.TorusSideHandleLoopWitness
