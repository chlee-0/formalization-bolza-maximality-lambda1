/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleEdgeCells
public import Mathlib.Topology.Path
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleEdgePaths

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open TorusSideHandleEdgeCells

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem interval_symm_zero : edgeInterval.symm 0 = StdSimplex.single 0 := by
  apply edgeInterval.injective
  rw [edgeInterval.apply_symm_apply, edgeInterval_single_zero]

private theorem interval_symm_one : edgeInterval.symm 1 = StdSimplex.single 1 := by
  apply edgeInterval.injective
  rw [edgeInterval.apply_symm_apply, edgeInterval_single_one]

/-- Traverse the labelled edge from corner zero to corner one. -/
def edgePath (R : CellRealization K M) (a : Fin e) :
    Path (R.vertexPoint (R.edgeCorner a 0)) (R.vertexPoint (R.edgeCorner a 1)) where
  toFun t := R.edgeMap a (edgeInterval.symm t)
  continuous_toFun := (R.edgeMap a).continuous.comp edgeInterval.symm.continuous
  source' := by rw [interval_symm_zero, R.edgeVertex]
  target' := by rw [interval_symm_one, R.edgeVertex]

theorem edgePath_range (R : CellRealization K M) (a : Fin e) :
    range (edgePath R a) = range (R.edgeMap a) := by
  change range (R.edgeMap a ∘ edgeInterval.symm) = _
  rw [range_comp, edgeInterval.symm.surjective.range_eq, image_univ]

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem edgePath_collision (R : CellRealization K M) (a : Fin e) {s t : unitInterval}
    (he : edgePath R a s = edgePath R a t) : s = t ∨ R.edgeCorner a 0 = R.edgeCorner a 1 ∧
      ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  have h : R.edgeMap a (edgeInterval.symm s) = R.edgeMap a (edgeInterval.symm t) := he
  rcases edgePoint_eq_cases R h with ⟨_, heq⟩ | ⟨i, j, hi, hj, hc⟩
  · exact Or.inl (edgeInterval.symm.injective heq)
  · have hs : s = edgeInterval (StdSimplex.single i) :=
      (edgeInterval.apply_symm_apply s).symm.trans (congrArg edgeInterval hi)
    have ht : t = edgeInterval (StdSimplex.single j) :=
      (edgeInterval.apply_symm_apply t).symm.trans (congrArg edgeInterval hj)
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact Or.inl (hs.trans ht.symm)
    · exact Or.inr ⟨hc, Or.inl ⟨hs.trans edgeInterval_single_zero, ht.trans edgeInterval_single_one⟩⟩
    · exact Or.inr ⟨hc.symm, Or.inr ⟨hs.trans edgeInterval_single_one, ht.trans edgeInterval_single_zero⟩⟩
    · exact Or.inl (hs.trans ht.symm)

/-- Parametrize the actual closed edge in the chosen vertex order.
Any repeated value occurs at the two endpoints of a loop edge. -/
theorem exists_oriented_edge_path (R : CellRealization K M) (a : Fin e) {x y : Fin v}
    (hend : M.ends a = s(x, y)) :
    ∃ P : Path (R.vertexPoint x) (R.vertexPoint y), range P = range (R.edgeMap a) ∧
      ∀ s t : unitInterval, P s = P t →
        s = t ∨ x = y ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  rcases Sym2.eq_iff.mp ((R.edgeEnds a).symm.trans hend) with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · let P := (edgePath R a).cast (congrArg R.vertexPoint hx.symm) (congrArg R.vertexPoint hy.symm)
    refine ⟨P, edgePath_range R a, fun s t he => ?_⟩
    rcases edgePath_collision R a he with heq | ⟨hc, hst⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hx.symm.trans (hc.trans hy), hst⟩
  · let P := (edgePath R a).symm.cast (congrArg R.vertexPoint hx.symm) (congrArg R.vertexPoint hy.symm)
    refine ⟨P, ?_, fun s t he => ?_⟩
    · change range (edgePath R a).symm = _
      rw [Path.symm_range, edgePath_range]
    · change edgePath R a (unitInterval.symm s) = edgePath R a (unitInterval.symm t) at he
      rcases edgePath_collision R a he with heq | ⟨hc, hst⟩
      · exact Or.inl (unitInterval.symm_involutive.injective heq)
      · refine Or.inr ⟨hx.symm.trans (hc.symm.trans hy), ?_⟩
        rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact Or.inr ⟨unitInterval.symm_involutive.injective (hs.trans unitInterval.symm_one.symm),
            unitInterval.symm_involutive.injective (ht.trans unitInterval.symm_zero.symm)⟩
        · exact Or.inl ⟨unitInterval.symm_involutive.injective (hs.trans unitInterval.symm_zero.symm),
            unitInterval.symm_involutive.injective (ht.trans unitInterval.symm_one.symm)⟩

end Bolza.TorusSideHandleEdgePaths
