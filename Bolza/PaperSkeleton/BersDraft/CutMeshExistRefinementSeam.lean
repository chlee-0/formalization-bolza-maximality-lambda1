/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementHeight
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSeam

open Set
open ThinPartNativeHalfspaces ThinPartTriangleSquare
open HyperellipticMidpoint CutMeshEqualityPantsNativeMidpoint CutMeshExistRefinementHeight
open scoped UpperHalfPlane

/-- The line through the two midpoints incident to `x` separates that corner
from the two other corners and their common midpoint. -/
theorem corner_height_signs (x y z : ℍ) (h : determinant x y z ≠ 0) :
    let a := midpoint x y
    let c := midpoint x z
    let f := height a c (determinant x y z)
    0 < f x ∧ f y < 0 ∧ f z < 0 ∧ f (midpoint y z) < 0 ∧ f a = 0 ∧ f c = 0 := by
  dsimp only
  obtain ⟨u, hu, hu', hxy⟩ := midpoint_affine x y
  obtain ⟨v, hv, hv', hxz⟩ := midpoint_affine x z
  obtain ⟨t, ht, ht', hyz⟩ := midpoint_affine y z
  let d := determinant x y z
  let f := height (midpoint x y) (midpoint x z) d
  change 0 < f x ∧ f y < 0 ∧ f z < 0 ∧ f (midpoint y z) < 0 ∧
    f (midpoint x y) = 0 ∧ f (midpoint x z) = 0
  have hd : 0 < d ^ 2 := sq_pos_of_ne_zero h
  have hx : f x = u * v * d ^ 2 := by
    dsimp only [f, d, height]
    unfold determinant
    rw [hxy, hxz]
    dsimp
    ring
  have hy : f y = -((1 - u) * v * d ^ 2) := by
    dsimp only [f, d, height]
    unfold determinant
    rw [hxy, hxz]
    dsimp
    ring
  have hz : f z = -(u * (1 - v) * d ^ 2) := by
    dsimp only [f, d, height]
    unfold determinant
    rw [hxy, hxz]
    dsimp
    ring
  have hy' : f y < 0 := by rw [hy]; exact neg_neg_of_pos (mul_pos (mul_pos (sub_pos.mpr hu') hv) hd)
  have hz' : f z < 0 := by rw [hz]; exact neg_neg_of_pos (mul_pos (mul_pos hu (sub_pos.mpr hv')) hd)
  refine ⟨?_, hy', hz', ?_, ?_, ?_⟩
  · rw [hx]
    exact mul_pos (mul_pos hu hv) hd
  · change height _ _ _ (midpoint y z) < 0
    rw [height_segment_formula _ _ _ hyz]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht') hy') (mul_neg_of_pos_of_neg ht hz')
  · dsimp only [f, height, determinant]
    ring
  · dsimp only [f, height, determinant]
    ring

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSeam
