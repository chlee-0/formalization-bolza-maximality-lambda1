/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleIndexedDefect
public import Bolza.TorusSideHandleIndexedPartition
import Bolza.TorusSideHandleSideEuler

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleIndexedEuler

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleIndexedDefect TorusSideHandleIndexedPartition TorusSideHandleSideEuler

/-- Every realized piece of the single separating cut has Euler count −1.
The two disjoint open sides each have positive area. -/
theorem mesh_euler_eq_neg_one {X : GenusTwo} {ξ : SimpleGeodesic X.val}
    {A : Collars (fun _ : Fin 1 => ξ)} (D : Core A) (hsep : ¬ IsPreconnected (range ξ.path)ᶜ)
    (T : ∀ k, RealizedPiece D k) (k : Fin D.count) :
    ((T k).v : ℤ) - (T k).e + (T k).f = -1 := by
  obtain ⟨i, j, hij, hall⟩ := exists_two_indices D hsep
  have hcover : D.side i ∪ D.side j = (range ξ.path)ᶜ := by
    rw [← side_cover D]
    refine Subset.antisymm (union_subset (subset_iUnion D.side i) (subset_iUnion D.side j)) ?_
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    rcases hall l with rfl | rfl
    · exact Or.inl hl
    · exact Or.inr hl
  obtain ⟨hi, hj⟩ := euler_eq_neg_one_of_two_side_areas X ξ (D.sideOpen i) (D.sideOpen j)
    (D.sideConnected i).nonempty (D.sideConnected j).nonempty (D.sideDisjoint hij) hcover
    (area_eq_neg_two_pi_mul_mesh_euler (T i)) (area_eq_neg_two_pi_mul_mesh_euler (T j))
  rcases hall k with rfl | rfl
  · exact hi
  · exact hj

end Bolza.TorusSideHandleIndexedEuler
