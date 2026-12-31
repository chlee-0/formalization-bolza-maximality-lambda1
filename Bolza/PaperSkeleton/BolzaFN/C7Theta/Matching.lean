/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.BranchMarks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching

open Set
open SphereMarking (Ambient Sphere axis)
open BranchMarks (label label_axis)

/-- Closed spherical edges 01, 23, 45 in the fixed branch labeling. -/
def edge (i : Fin 3) : Set Sphere :=
  ![{p : Sphere | p.val 0 = 0 ∧ p.val 1 ≤ 0 ∧ 0 ≤ p.val 2},
    {p : Sphere | p.val 1 = 0 ∧ p.val 2 ≤ 0 ∧ 0 ≤ p.val 0},
    {p : Sphere | p.val 2 = 0 ∧ p.val 0 ≤ 0 ∧ 0 ≤ p.val 1}] i

theorem edge_endpoints (i : Fin 3) :
    label (![0, 2, 4] i) ∈ edge i ∧ label (![1, 3, 5] i) ∈ edge i := by
  fin_cases i <;>
    norm_num [edge, label_axis, axis, PiLp.neg_apply, PiLp.single_apply, Pi.single_apply]

private theorem coordinates_not_all_zero (p : Sphere)
    (h0 : p.val 0 = 0) (h1 : p.val 1 = 0) (h2 : p.val 2 = 0) : False := by
  have hcoords (k : Fin 3) : p.val k = 0 := by
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have hz : (p : Ambient) = 0 := by
    ext k
    exact hcoords k
  have hm : dist (p : Ambient) 0 = 1 := p.property
  rw [hz, dist_self] at hm
  exact zero_ne_one hm

private theorem disjoint_zero_one : Disjoint (edge 0) (edge 1) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  change p.val 0 = 0 ∧ p.val 1 ≤ 0 ∧ 0 ≤ p.val 2 at hp
  change p.val 1 = 0 ∧ p.val 2 ≤ 0 ∧ 0 ≤ p.val 0 at hq
  exact coordinates_not_all_zero p hp.1 hq.1 (le_antisymm hq.2.1 hp.2.2)

private theorem disjoint_zero_two : Disjoint (edge 0) (edge 2) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  change p.val 0 = 0 ∧ p.val 1 ≤ 0 ∧ 0 ≤ p.val 2 at hp
  change p.val 2 = 0 ∧ p.val 0 ≤ 0 ∧ 0 ≤ p.val 1 at hq
  exact coordinates_not_all_zero p hp.1 (le_antisymm hp.2.1 hq.2.2) hq.1

private theorem disjoint_one_two : Disjoint (edge 1) (edge 2) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  change p.val 1 = 0 ∧ p.val 2 ≤ 0 ∧ 0 ≤ p.val 0 at hp
  change p.val 2 = 0 ∧ p.val 0 ≤ 0 ∧ 0 ≤ p.val 1 at hq
  exact coordinates_not_all_zero p (le_antisymm hq.2.1 hp.2.2) hp.1 hq.1

/-- The chosen three closed edges share no point on the marked sphere. -/
theorem edge_disjoint : Pairwise (fun i j : Fin 3 => Disjoint (edge i) (edge j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact disjoint_zero_one
    | exact disjoint_zero_one.symm
    | exact disjoint_zero_two
    | exact disjoint_zero_two.symm
    | exact disjoint_one_two
    | exact disjoint_one_two.symm

theorem lifted_edges_disjoint :
    Pairwise (fun i j : Fin 3 =>
      Disjoint (BranchMarks.quotientMap ⁻¹' edge i) (BranchMarks.quotientMap ⁻¹' edge j)) :=
  fun _ _ hij => (edge_disjoint hij).preimage BranchMarks.quotientMap

end Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching
