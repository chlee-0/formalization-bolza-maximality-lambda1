/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentRealize
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSegmentArc
public import Bolza.Gendulphe.ContiguityForest.Base
import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientContiguitySupport

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientCrossing
open HyperellipticQuotientSegment HyperellipticQuotientSegmentRealize
open Bolza.Gendulphe.ContiguityForest.Base
open Set

variable {X : GenusTwo}

/-- Label the branch fibers by their unique fixed representatives. -/
def fixedLabels (h : Hyperelliptic X) : Fin 6 ≃ ↥(fixedPoints h) := by
  letI := (fixedPoints_finite h).fintype
  exact (Fintype.equivFinOfCardEq
    ((Set.fintypeCard_eq_ncard (fixedPoints h)).trans (fixedPoints_ncard h))).symm

/-- Adjacency records both directions of the nearest relation. A witness
segment is retained when a geometric edge is selected. -/
def support (h : Hyperelliptic X) (v : Fin 6 ≃ ↥(fixedPoints h)) : SimpleGraph (Fin 6) where
  Adj i j := Nearest h (v i).val (v j).val ∨ Nearest h (v j).val (v i).val
  symm := ⟨fun _ _ he => he.elim Or.inr Or.inl⟩
  loopless := ⟨fun i he => he.elim (fun hi => hi.2.2.1 rfl) (fun hi => hi.2.2.1 rfl)⟩

theorem support_noIsolated (h : Hyperelliptic X) (v : Fin 6 ≃ ↥(fixedPoints h)) :
    NoIsolated (support h v) := by
  intro i
  obtain ⟨y, hy⟩ := exists_nearest h (v i).property
  let y' : ↥(fixedPoints h) := ⟨y, hy.2.1⟩
  have he : v (v.symm y') = y' := v.apply_symm_apply y'
  refine ⟨v.symm y', Or.inl ?_⟩
  simpa only [he] using hy

/-- A directed representative of an unoriented support edge. The minimizing
segment is part of the data, so equal-length choices are available. -/
structure NearestEdge (h : Hyperelliptic X) where
  source : X.val.carrier
  target : X.val.carrier
  nearest : Nearest h source target
  segment : MinimizingSegment X.val source target

theorem support_edge (h : Hyperelliptic X) (v : Fin 6 ≃ ↥(fixedPoints h)) {i j : Fin 6}
    (he : (support h v).Adj i j) : ∃ e : NearestEdge h,
    ({e.source, e.target} : Set X.val.carrier) = {(v i).val, (v j).val} := by
  rcases he with h₁ | h₂
  · obtain ⟨S⟩ := exists_minimizingSegment X.val (v i).val (v j).val
    exact ⟨⟨_, _, h₁, S⟩, rfl⟩
  · obtain ⟨S⟩ := exists_minimizingSegment X.val (v j).val (v i).val
    refine ⟨⟨_, _, h₂, S⟩, ?_⟩
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, or_comm]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientContiguitySupport
