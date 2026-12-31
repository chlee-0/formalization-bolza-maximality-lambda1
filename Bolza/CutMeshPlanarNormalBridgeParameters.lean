/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBridgeParameters

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

def midpoint : EdgeDomain := edgeInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩

theorem midpoint_coordinate : (edgeInterval midpoint).val = 1 / 2 := by
  rw [midpoint, edgeInterval.apply_symm_apply]

theorem midpoint_ne_endpoint (j : Fin 2) : midpoint ≠ StdSimplex.single j := by
  intro h
  have hc : (edgeInterval midpoint).val = (edgeInterval (StdSimplex.single j)).val :=
    congrArg (fun t : EdgeDomain => (edgeInterval t).val) h
  rw [midpoint_coordinate] at hc
  fin_cases j
  · change (1 / 2 : ℝ) = (edgeInterval (StdSimplex.single (0 : Fin 2))).val at hc
    rw [edgeInterval_single_zero] at hc
    change (1 / 2 : ℝ) = 0 at hc
    norm_num at hc
  · change (1 / 2 : ℝ) = (edgeInterval (StdSimplex.single (1 : Fin 2))).val at hc
    rw [edgeInterval_single_one] at hc
    change (1 / 2 : ℝ) = 1 at hc
    norm_num at hc

theorem midpoint_open : midpoint ∈ positiveWeights := by
  rcases edge_positive_or_vertex midpoint with h | ⟨j, h⟩
  · exact h
  · exact (midpoint_ne_endpoint j h).elim

/-- On the deleted bridge use the closed halves of its common parameter
interval. Every other retained label belongs to the side of its initial
vertex. -/
def bridgeParameters (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    (bank : Bool) (d : Fin e) : Set EdgeDomain := by
  classical
  exact if d = a then
    if bank = true then {t | (edgeInterval t).val ≤ 1 / 2}
    else {t | 1 / 2 ≤ (edgeInterval t).val}
    else if side (R.edgeCorner d 0) ↔ bank = true then univ else ∅

theorem bridgeParameters_closed (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    (bank : Bool) (d : Fin e) : IsClosed (bridgeParameters R a side bank d) := by
  classical
  have hc : Continuous (fun t : EdgeDomain => (edgeInterval t).val) :=
    continuous_subtypeVal.comp edgeInterval.continuous
  unfold bridgeParameters
  split
  · split
    · exact isClosed_le hc continuous_const
    · exact isClosed_le continuous_const hc
  · split
    · exact isClosed_univ
    · exact isClosed_empty

theorem bridgeParameters_cover (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    (d : Fin e) (t : EdgeDomain) :
    t ∈ bridgeParameters R a side true d ∨ t ∈ bridgeParameters R a side false d := by
  classical
  by_cases hd : d = a
  · simpa [bridgeParameters, hd] using
      le_total (edgeInterval t).val (1 / 2 : ℝ)
  · by_cases hs : side (R.edgeCorner d 0) <;> simp [bridgeParameters, hd, hs]

theorem bridgeParameters_overlap (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    {d : Fin e} {t : EdgeDomain}
    (hp : t ∈ bridgeParameters R a side true d) (hn : t ∈ bridgeParameters R a side false d) :
    d = a ∧ t = midpoint := by
  classical
  by_cases hd : d = a
  · have hp' : (edgeInterval t).val ≤ 1 / 2 := by simpa [bridgeParameters, hd] using hp
    have hn' : (1 / 2 : ℝ) ≤ (edgeInterval t).val := by simpa [bridgeParameters, hd] using hn
    refine ⟨hd, edgeInterval.injective (Subtype.ext ?_)⟩
    rw [midpoint, edgeInterval.apply_symm_apply]
    exact le_antisymm hp' hn'
  · by_cases hs : side (R.edgeCorner d 0)
    · simp [bridgeParameters, hd, hs] at hn
    · simp [bridgeParameters, hd, hs] at hp

theorem endpoint_mem_bridgeParameters (R : CellRealization K M) (a : Fin e) (side : Fin v → Prop)
    (hzero : side (R.edgeCorner a 0)) (hone : ¬ side (R.edgeCorner a 1))
    (d : Fin e) (hd : d = a ∨ (side (R.edgeCorner d 0) ↔ side (R.edgeCorner d 1)))
    (bank : Bool) (j : Fin 2) :
    StdSimplex.single j ∈ bridgeParameters R a side bank d ↔
      (side (R.edgeCorner d j) ↔ bank = true) := by
  classical
  by_cases he : d = a
  · subst d
    fin_cases j <;> cases bank <;>
      norm_num [bridgeParameters, edgeInterval_single_zero, edgeInterval_single_one, hzero, hone]
  · have hends := hd.resolve_left he
    fin_cases j
    · by_cases hs : side (R.edgeCorner d 0) <;> cases bank <;> simp [bridgeParameters, he, hs]
    · by_cases hs : side (R.edgeCorner d 0) <;> cases bank <;>
        simp [bridgeParameters, he, ← hends, hs]

end Bolza.CutMeshPlanarNormalBridgeParameters
