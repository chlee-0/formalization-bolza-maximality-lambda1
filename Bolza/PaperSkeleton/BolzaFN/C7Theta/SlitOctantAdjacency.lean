/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantPath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantAdjacency

open Set Topology
open SphereMarking (Ambient Sphere)
open SlitComplement (uncut)
open SlitOctantPath (sign sign_ne_zero direction direction_coord ne_zero_of_coord
  edge_coord_zero center joined_center)

def retained (v : Fin 3 → Bool) (i : Fin 3) : Prop :=
  ![v 1 = true ∨ v 2 = false, v 2 = true ∨ v 0 = false,
    v 0 = true ∨ v 1 = false] i

private def edgeVector (v : Fin 3 → Bool) (i : Fin 3) : Ambient :=
  WithLp.toLp 2 (fun j => if j = i then 0 else sign (v j))

private theorem edgeVector_ne_zero (v : Fin 3 → Bool) (i : Fin 3) : edgeVector v i ≠ 0 := by
  have h : i + 1 ≠ i := by fin_cases i <;> decide +kernel
  apply ne_zero_of_coord (i := i + 1)
  change (if i + 1 = i then 0 else sign (v (i + 1))) ≠ 0
  rw [if_neg h]
  exact sign_ne_zero _

private def midpoint (v : Fin 3 → Bool) (i : Fin 3) : Sphere :=
  direction (edgeVector v i) (edgeVector_ne_zero v i)

private theorem midpoint_zero (v : Fin 3 → Bool) (i : Fin 3) : (midpoint v i).val i = 0 := by
  rw [midpoint, direction_coord]
  change ‖edgeVector v i‖⁻¹ * (if i = i then 0 else sign (v i)) = 0
  rw [if_pos rfl, mul_zero]

private theorem midpoint_coord (v : Fin 3 → Bool) {i j : Fin 3} (hj : j ≠ i) :
    (midpoint v i).val j = ‖edgeVector v i‖⁻¹ * sign (v j) := by
  rw [midpoint, direction_coord]
  change ‖edgeVector v i‖⁻¹ * (if j = i then 0 else sign (v j)) = _
  rw [if_neg hj]

private theorem midpoint_pos (v : Fin 3 → Bool) {i j : Fin 3} (hj : j ≠ i) (hv : v j = true) :
    0 < (midpoint v i).val j := by
  rw [midpoint_coord v hj, hv, show sign true = 1 from rfl, mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr (edgeVector_ne_zero v i))

private theorem midpoint_neg (v : Fin 3 → Bool) {i j : Fin 3} (hj : j ≠ i) (hv : v j = false) :
    (midpoint v i).val j < 0 := by
  rw [midpoint_coord v hj, hv, show sign false = -1 from rfl, mul_neg_one]
  exact neg_neg_of_pos (inv_pos.mpr (norm_pos_iff.mpr (edgeVector_ne_zero v i)))

private theorem midpoint_mem (v : Fin 3 → Bool) (i : Fin 3) (h : retained v i) :
    midpoint v i ∈ uncut := by
  intro hcut
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcut
  by_cases hji : j = i
  · subst j
    fin_cases i
    · rcases (show v 1 = true ∨ v 2 = false from h) with ha | hb
      · exact (midpoint_pos v (by decide +kernel : (1 : Fin 3) ≠ 0) ha).not_ge hj.2.1
      · exact (midpoint_neg v (by decide +kernel : (2 : Fin 3) ≠ 0) hb).not_ge hj.2.2
    · rcases (show v 2 = true ∨ v 0 = false from h) with ha | hb
      · exact (midpoint_pos v (by decide +kernel : (2 : Fin 3) ≠ 1) ha).not_ge hj.2.1
      · exact (midpoint_neg v (by decide +kernel : (0 : Fin 3) ≠ 1) hb).not_ge hj.2.2
    · rcases (show v 0 = true ∨ v 1 = false from h) with ha | hb
      · exact (midpoint_pos v (by decide +kernel : (0 : Fin 3) ≠ 2) ha).not_ge hj.2.1
      · exact (midpoint_neg v (by decide +kernel : (1 : Fin 3) ≠ 2) hb).not_ge hj.2.2
  · have hz := edge_coord_zero j hj
    rw [midpoint_coord v hji] at hz
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (edgeVector_ne_zero v i))) (sign_ne_zero _) hz

/-- Adjacent octants join through the midpoint of their common edge
whenever that edge is retained. -/
theorem adjacent (v w : Fin 3 → Bool) (i : Fin 3) (h : retained v i)
    (hw : ∀ j ≠ i, w j = v j) : JoinedIn uncut (center v) (center w) := by
  have hv (j : Fin 3) : 0 ≤ sign (v j) * (midpoint v i).val j := by
    by_cases hj : j = i
    · subst j
      rw [midpoint_zero, mul_zero]
    · cases hjv : v j
      · rw [show sign false = -1 from rfl, neg_one_mul]
        exact neg_nonneg.mpr (midpoint_neg v hj hjv).le
      · rw [show sign true = 1 from rfl, one_mul]
        exact (midpoint_pos v hj hjv).le
  have hcompat (j : Fin 3) : 0 ≤ sign (w j) * (midpoint v i).val j := by
    by_cases hj : j = i
    · subst j
      rw [midpoint_zero, mul_zero]
    · exact (congrArg (fun x => 0 ≤ sign x * (midpoint v i).val j) (hw j hj)).mpr (hv j)
  have hp := midpoint_mem v i h
  exact (joined_center v hp hv).symm.trans (joined_center w hp hcompat)

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitOctantAdjacency
