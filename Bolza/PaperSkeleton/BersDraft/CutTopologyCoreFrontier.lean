/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyBandClosure
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier

open Set Topology Model Geodesics CutTopologyCuffCylinder CutTopologyTruncation
open CutTopologyBandClosure

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

private theorem signedRadius_abs (s : Bool) : |(signedRadius s).val| = 1 := by
  cases s <;> norm_num [signedRadius]

private theorem exists_signedRadius (s : Radial) (h : |s.val| = 1) :
    ∃ b : Bool, s = signedRadius b := by
  by_cases hs : 0 ≤ s.val
  · rw [abs_of_nonneg hs] at h
    exact ⟨true, Subtype.ext h⟩
  · rw [abs_of_neg (lt_of_not_ge hs), neg_eq_iff_eq_neg] at h
    exact ⟨false, Subtype.ext h⟩

/-- The frontier of the truncated core is the union of the six signed circles. -/
theorem truncatedCore_frontier (A : CuffCollars c) :
    frontier (truncatedCore A) = ⋃ q : Fin 3 × Bool, boundary A q := by
  rw [truncatedCore, frontier_compl, frontier, (isOpen_iUnion (removedBand_open A)).interior_eq,
    closure_iUnion_of_finite]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hnot⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [closure_removedBand] at hi
    obtain ⟨u, hu, rfl⟩ := hi
    change |u.1.val| ≤ (1 : ℝ) at hu
    have hge : 1 ≤ |u.1.val| := by
      apply le_of_not_gt
      intro hlt
      exact hnot (mem_iUnion.mpr ⟨i, u, hlt, rfl⟩)
    obtain ⟨b, hb⟩ := exists_signedRadius u.1 (le_antisymm hu hge)
    exact mem_iUnion.mpr ⟨(i, b), u.2, congrArg (ambientChart A i) (Prod.ext hb.symm rfl)⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨q.1, ?_⟩, boundary_subset_core A q hq⟩
    rw [closure_removedBand]
    obtain ⟨θ, rfl⟩ := hq
    exact ⟨(signedRadius q.2, θ), (signedRadius_abs q.2).le, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
