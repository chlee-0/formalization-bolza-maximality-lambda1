/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalRimEndpoints
public import Bolza.CutMeshPlanarNormalBridgeParameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusTreeCutHalfSlots

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRim

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

def halfParameter (j : Fin 2) : Set unitInterval :=
  if j = 0 then Iic (edgeInterval midpoint) else Ici (edgeInterval midpoint)

private theorem finTwo_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mem_halfParameter_zero (u : unitInterval) :
    u ∈ halfParameter 0 ↔ u ≤ edgeInterval midpoint := by
  have h : halfParameter 0 = Iic (edgeInterval midpoint) := if_pos rfl
  rw [h] <;> rfl

private theorem mem_halfParameter_one (u : unitInterval) :
    u ∈ halfParameter 1 ↔ edgeInterval midpoint ≤ u := by
  have h : halfParameter 1 = Ici (edgeInterval midpoint) := if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)
  rw [h] <;> rfl

def halfSlot (R : CellRealization K M) (x : RimEnd M removed) : Set (TreeCut R removed) :=
  (fun u => cutSide R removed x.1.val (edgeInterval.symm u)) '' halfParameter x.2

def slotMidpoints (R : CellRealization K M) (removed : Finset (Fin e)) : Set (TreeCut R removed) :=
  Set.range fun p : CutMeshPlanarNormalBridgeRim.RetainedSlot M removed =>
    cutSide R removed p.val midpoint

theorem halfSlot_closed (R : CellRealization K M) [T2Space (TreeCut R removed)]
    (x : RimEnd M removed) : IsClosed (halfSlot R x) := by
  have h : IsClosed (halfParameter x.2) := by
    unfold halfParameter
    split
    · exact isClosed_Iic
    · exact isClosed_Ici
  exact (h.isCompact.image
    ((cutSide_continuous R removed x.1.val).comp edgeInterval.symm.continuous)).isClosed

theorem retainedRim_subset_halfSlots (R : CellRealization K M) :
    retainedRim R removed ⊆ ⋃ x : RimEnd M removed, halfSlot R x := by
  rintro _ ⟨p, hp, t, rfl⟩
  rcases le_total (edgeInterval t) (edgeInterval midpoint) with h | h
  · exact mem_iUnion.mpr ⟨(⟨p, hp⟩, 0), edgeInterval t, (mem_halfParameter_zero _).mpr h,
      congrArg (cutSide R removed p) (edgeInterval.symm_apply_apply t)⟩
  · exact mem_iUnion.mpr ⟨(⟨p, hp⟩, 1), edgeInterval t, (mem_halfParameter_one _).mpr h,
      congrArg (cutSide R removed p) (edgeInterval.symm_apply_apply t)⟩

theorem endPoint_mem_halfSlot (R : CellRealization K M) (x : RimEnd M removed) :
    endPoint R x ∈ halfSlot R x := by
  refine ⟨edgeInterval (StdSimplex.single x.2), ?_, ?_⟩
  · rcases x with ⟨p, j⟩
    change edgeInterval (StdSimplex.single j) ∈ halfParameter j
    rcases finTwo_cases j with rfl | rfl
    · rw [edgeInterval_single_zero]
      exact (mem_halfParameter_zero _).mpr (edgeInterval midpoint).property.1
    · rw [edgeInterval_single_one]
      exact (mem_halfParameter_one _).mpr (edgeInterval midpoint).property.2
  · change cutSide R removed x.1.val (edgeInterval.symm (edgeInterval (StdSimplex.single x.2))) =
      cutSide R removed x.1.val (StdSimplex.single x.2)
    rw [edgeInterval.symm_apply_apply]

theorem flag_eq_of_halfParameter {i j : Fin 2}
    (h : edgeInterval (StdSimplex.single j) ∈ halfParameter i) : j = i := by
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · rfl
  · rw [edgeInterval_single_one] at h
    have h' : (1 : ℝ) ≤ (edgeInterval midpoint).val := (mem_halfParameter_zero _).mp h
    rw [midpoint_coordinate] at h'
    norm_num at h'
  · rw [edgeInterval_single_zero] at h
    have h' : (edgeInterval midpoint).val ≤ (0 : ℝ) := (mem_halfParameter_one _).mp h
    rw [midpoint_coordinate] at h'
    norm_num at h'
  · rfl

theorem flag_eq_of_shared_halfParameter {i j : Fin 2} {u : unitInterval}
    (hi : u ∈ halfParameter i) (hj : u ∈ halfParameter j) (hm : u ≠ edgeInterval midpoint) : i = j := by
  rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases j with rfl | rfl
  · rfl
  · exact (hm (le_antisymm ((mem_halfParameter_zero _).mp hi) ((mem_halfParameter_one _).mp hj))).elim
  · exact (hm (le_antisymm ((mem_halfParameter_zero _).mp hj) ((mem_halfParameter_one _).mp hi))).elim
  · rfl

end Bolza.G4AnnulusTreeCutHalfSlots
