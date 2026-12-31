/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFaceExtension
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceValues

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_positive_or_vertex)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsUnsewnSlots (side_of_open_side)
open scoped BigOperators

/-- Starting heights at the three vertices, in cyclic order. -/
def cornerHeight (k : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then 0 else if i = 1 then k 0 else k 0 + k 1

private theorem cornerHeight_next (k : Fin 3 → ℤ) (hk : (∑ i, k i) = 0) (i : Fin 3) :
    cornerHeight k (i + 1) = cornerHeight k i + k i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi with rfl | rfl | rfl
  · change cornerHeight k 1 = cornerHeight k 0 + k 0
    norm_num [cornerHeight]
  · change cornerHeight k 2 = cornerHeight k 1 + k 1
    norm_num [cornerHeight]
  · change cornerHeight k 0 = cornerHeight k 2 + k 2
    rw [Fin.sum_univ_three] at hk
    norm_num [cornerHeight] <;> omega

private theorem vertexCorner_injective :
    Function.Injective (fun i : Fin 3 => (StdSimplex.single i : FaceDomain)) := by
  intro i j h
  by_contra hne
  have hrev : j ≠ i := fun hji => hne hji.symm
  have he := congrArg (fun z : FaceDomain => z.weights i) h
  simpa [StdSimplex.weights_single, Finsupp.single_apply, hne, hrev] using he

private theorem side_functions_agree (g : Fin 3 → C(EdgeDomain, ℝ)) (v : Fin 3 → ℝ)
    (hv : ∀ i j, g i (StdSimplex.single j) = v (sideCorner i j)) {i j : Fin 3} {s t : EdgeDomain}
    (h : StdSimplex.map (sideCorner i) s = StdSimplex.map (sideCorner j) t) : g i s = g j t := by
  rcases edge_positive_or_vertex s with hs | ⟨a, rfl⟩
  · have hij := side_of_open_side hs h
    subst j
    exact congrArg (g i) (side_map_injective i h)
  · rcases edge_positive_or_vertex t with ht | ⟨b, rfl⟩
    · have hji := side_of_open_side ht h.symm
      subst j
      exact congrArg (g i) (side_map_injective i h)
    · simp only [StdSimplex.map_single] at h
      exact (hv i a).trans ((congrArg v (vertexCorner_injective h)).trans (hv j b).symm)

/-- Real side lifts starting at zero with a total increment of zero become
compatible on the triangle boundary after adding the successive heights. -/
theorem exists_face_lift_of_zero_sum (G : Fin 3 → C(EdgeDomain, ℝ)) (k : Fin 3 → ℤ)
    (hstart : ∀ i, G i (StdSimplex.single 0) = 0)
    (hend : ∀ i, G i (StdSimplex.single 1) = (k i : ℝ)) (hzero : (∑ i, k i) = 0) :
    ∃ H : C(FaceDomain, ℝ), ∀ i t,
      H (StdSimplex.map (sideCorner i) t) = G i t + (cornerHeight k i : ℝ) := by
  let A (i : Fin 3) : C(EdgeDomain, ℝ) :=
    ⟨fun t => G i t + (cornerHeight k i : ℝ), (G i).continuous.add continuous_const⟩
  have hvertex (i : Fin 3) (j : Fin 2) : A i (StdSimplex.single j) =
      (cornerHeight k (sideCorner i j) : ℝ) := by
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · change G i (StdSimplex.single 0) + (cornerHeight k i : ℝ) = (cornerHeight k i : ℝ)
      rw [hstart, zero_add]
    · change G i (StdSimplex.single 1) + (cornerHeight k i : ℝ) = (cornerHeight k (i + 1) : ℝ)
      have hnext : (cornerHeight k (i + 1) : ℝ) = (cornerHeight k i : ℝ) + (k i : ℝ) := by
        simpa only [Int.cast_add] using congrArg (fun n : ℤ => (n : ℝ)) (cornerHeight_next k hzero i)
      rw [hend, hnext]
      exact add_comm _ _
  exact TorusSideHandleFaceExtension.exists_extend_real_sides A
    (fun _ _ _ _ h => side_functions_agree A (fun i : Fin 3 => (cornerHeight k i : ℝ)) hvertex h)

end Bolza.TorusSideHandleFaceValues
