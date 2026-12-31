/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement

open Set
open ThinPartFanMeasure
open HyperellipticMidpoint CutMeshEqualityPantsNativeMidpoint
open scoped UpperHalfPlane

/-- Unordered endpoint pairs of the subedges at a fixed midpoint depth. -/
def edgePairs : ℕ → ℍ → ℍ → Set (Sym2 ℍ)
  | 0, p, q => {s(p, q)}
  | n + 1, p, q => edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q

theorem edgePairs_finite (n : ℕ) (p q : ℍ) : (edgePairs n p q).Finite := by
  induction n generalizing p q with
  | zero => exact finite_singleton _
  | succ n ih => exact (ih p _).union (ih _ q)

theorem edgePairs_comm (n : ℕ) (p q : ℍ) : edgePairs n p q = edgePairs n q p := by
  induction n generalizing p q with
  | zero =>
    change ({s(p, q)} : Set (Sym2 ℍ)) = {s(q, p)}
    rw [Sym2.eq_swap (a := p) (b := q)]
  | succ n ih =>
    change edgePairs n p (midpoint p q) ∪ edgePairs n (midpoint p q) q =
      edgePairs n q (midpoint q p) ∪ edgePairs n (midpoint q p) p
    rw [midpoint_comm q p, ih p _, ih (midpoint p q) q, union_comm]

theorem edgePairs_image (n : ℕ) (g : ℍ ≃ᵢ ℍ) (p q : ℍ) :
    Sym2.map g '' edgePairs n p q = edgePairs n (g p) (g q) := by
  induction n generalizing p q with
  | zero => simp only [edgePairs, image_singleton, Sym2.map_mk]
  | succ n ih => simp only [edgePairs, image_union, ih, isometry_midpoint]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
