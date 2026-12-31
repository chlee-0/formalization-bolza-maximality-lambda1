/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CoarseCompactReduction.SeparatingCutReadout
import Bolza.TorusTwoHoledCutSingleMesh
import Bolza.TorusSideHandleIndexedEuler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.CoarseCompactReduction.Wave5.SeparatingCut

open Set Topology MeasureTheory
open PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleIndexedPartition TorusSideHandleIndexedDefect TorusSideHandleIndexedEuler
open TorusTwoHoledCutSingleMesh
open CoarseCompactReduction.ContactReduction
open scoped BigOperators

private theorem cuff_union {Y : GenusTwo} (c : SimpleGeodesic Y.val) :
    (⋃ _ : Fin 1, range c.path) = range c.path := by
  exact iUnion_const _

private theorem frontier_eq_trace {Y : GenusTwo} {c : SimpleGeodesic Y.val}
    {A : Collars (fun _ : Fin 1 => c)} (D : Core A)
    (hsep : ¬ IsPreconnected (range c.path)ᶜ) (k : Fin D.count) :
    frontier (D.side k) = range c.path := by
  let B := {q : Fin 1 × Bool // D.incident q = k}
  have hcard : Nat.card B = 1 := boundaryCount_eq_one D hsep k
  have hpos : 0 < Nat.card B := by rw [hcard]; exact Nat.one_pos
  have hne : Nonempty B := (Nat.card_pos_iff.mp hpos).1
  letI bankNonempty : Nonempty B := hne
  rw [D.sideFrontier k]
  change (⋃ _ : B, range c.path) = range c.path
  exact iUnion_const _

private theorem side_area {Y : GenusTwo} {c : SimpleGeodesic Y.val}
    {A : Collars (fun _ : Fin 1 => c)} (D : Core A)
    (hsep : ¬ IsPreconnected (range c.path)ᶜ) (T : ∀ k, RealizedPiece D k)
    (k : Fin D.count) : (PaperSkeleton.Model.volume Y.val).real (D.side k) = 2 * Real.pi := by
  rw [area_eq_neg_two_pi_mul_mesh_euler (T k), mesh_euler_eq_neg_one D hsep T k]
  norm_num <;> ring

/-- The two actual components of a separating geodesic give a balanced cut.
The half-area identities use the realized mesh on the original metric. -/
theorem separatingCutReadout (Y : GenusTwo) : SeparatingCutReadout Y := by
  intro c hsep
  obtain ⟨A, D, hD⟩ := exists_single_cut_mesh_with_face_lifts Y c
  let T (k : Fin D.count) : RealizedPiece D k := (hD k).choose
  obtain ⟨i, j, hij, hall⟩ := exists_two_indices D hsep
  let label (b : Bool) := if b then j else i
  have hcover : D.side i ∪ D.side j = (range c.path)ᶜ := by
    rw [← side_cover D]
    refine Subset.antisymm (union_subset (subset_iUnion D.side i) (subset_iUnion D.side j)) ?_
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    rcases hall k with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  let K : BalancedCut Y.val :=
    { count := 1
      count_eq := Or.inl rfl
      curves := fun _ => c
      disjoint := fun p q hpq => (hpq (Subsingleton.elim p q)).elim
      side := fun b => D.side (label b)
      sides_disjoint := D.sideDisjoint hij
      openSide := fun b => D.sideOpen (label b)
      connectedSide := fun b => D.sideConnected (label b)
      complement := by rw [cuff_union]; exact hcover
      boundsEachSide := fun b => (frontier_eq_trace D hsep (label b)).trans (cuff_union c).symm
      halfArea := fun b => side_area D hsep T (label b) }
  refine ⟨K, rfl, cuff_union c, ?_⟩
  change (∑ _ : Fin 1, c.length) = c.length
  exact Fin.sum_univ_one _

end Bolza.CoarseCompactReduction.Wave5.SeparatingCut
