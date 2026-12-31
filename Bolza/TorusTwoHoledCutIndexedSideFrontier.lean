/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSides
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSideFrontier

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedBands TorusTwoHoledCutIndexedHalfTubes
open TorusTwoHoledCutIndexedSides

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

private theorem side_tube_has_owner (A : Collars c) (k : SideIndex A) (i : Fin n)
    {x : X.carrier} (hs : x ∈ side A k) (ht : x ∈ A.tube i) :
    ∃ b : Bool, owner A (i, b) = k := by
  obtain ⟨u, hu⟩ := (A.chart i).surjective ⟨x, ht⟩
  have he : ambientChart A i u = x := congrArg Subtype.val hu
  have hclear : x ∈ clearAt A 0 := ((mem_side_iff A k x).mp hs).choose
  have huClear : ambientChart A i u ∈ clearAt A 0 := by rwa [he]
  have hr := (chart_mem_clearAt_iff A 0 i u).mp huClear
  obtain ⟨b, p, hp⟩ := halfMap_exists A le_rfl i u hr
  refine ⟨b, ?_⟩
  by_contra hn
  have hxOwner : x ∈ side A (owner A (i, b)) := by
    rw [← he, ← hp]
    exact halfMap_mem_side A (i, b) p
  exact Set.disjoint_left.mp (side_disjoint A hn) hxOwner hs

/-- A cuff belongs to the frontier of the open side exactly when a signed
half-tube on that cuff belongs to the side. -/
theorem side_frontier (A : Collars c) (k : SideIndex A) :
    frontier (side A k) = ⋃ q : {q : Fin n × Bool // owner A q = k}, range (c q.val.1).path := by
  rw [(side_open A k).frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hn⟩
    have hcut : x ∈ ⋃ i, range (c i).path := by
      by_contra hno
      apply hn
      apply side_closed_in_clear A k
      refine ⟨hx, ?_⟩
      rwa [clearAt_zero]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hcut
    have ht : x ∈ A.tube i := by
      rw [← A.centerTrace i] at hi
      obtain ⟨θ, rfl⟩ := hi
      exact (A.chart i (PaperSkeleton.BersDraft.CutTopologyCuffCylinder.center, θ)).property
    obtain ⟨y, hy⟩ := mem_closure_iff.mp hx (A.tube i) (A.openTube i) ht
    obtain ⟨b, hb⟩ := side_tube_has_owner A k i hy.2 hy.1
    exact mem_iUnion.mpr ⟨⟨(i, b), hb⟩, hi⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp hx
    have hcut : x ∉ clearAt A 0 := by
      rw [clearAt_zero]
      intro h
      exact h (mem_iUnion.mpr ⟨q.val.1, hq⟩)
    have hs : x ∉ side A k := fun h => hcut ((mem_side_iff A k x).mp h).choose
    rw [← A.centerTrace q.val.1] at hq
    obtain ⟨θ, rfl⟩ := hq
    refine ⟨closure_mono ?_ (center_mem_half_closure A q.val θ), hs⟩
    rintro _ ⟨p, rfl⟩
    have howner : owner A q.val = k := q.property
    have hp := halfMap_mem_side A q.val p
    rw [howner] at hp
    exact hp

/-- Every component has a signed bank. Otherwise the open side would
be a nonempty clopen subset of the original connected surface. -/
theorem owner_surjective [NeZero n] (A : Collars c) : Function.Surjective (owner A) := by
  intro k
  by_contra h
  have hf : IsClosed (side A k) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra hxk
    have hfront : x ∈ frontier (side A k) := by
      rw [(side_open A k).frontier_eq]
      exact ⟨hx, hxk⟩
    rw [side_frontier A k] at hfront
    obtain ⟨q, _⟩ := mem_iUnion.mp hfront
    exact h ⟨q.val, q.property⟩
  letI surfaceConnected : ConnectedSpace X.carrier :=
    (projection_surjective X).connectedSpace (projection_continuous X)
  have he := IsClopen.eq_univ ⟨hf, side_open A k⟩ (side_connected A k).nonempty
  have hx : (c 0).path 0 ∈ side A k := he.symm ▸ mem_univ _
  have hc := ((mem_side_iff A k _).mp hx).choose
  rw [clearAt_zero] at hc
  exact hc (mem_iUnion.mpr ⟨0, mem_range_self 0⟩)

theorem finite_sides [NeZero n] (A : Collars c) : Finite (SideIndex A) :=
  Finite.of_surjective _ (owner_surjective A)

end Bolza.TorusTwoHoledCutIndexedSideFrontier
