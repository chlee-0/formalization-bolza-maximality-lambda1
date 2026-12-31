/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructTorusCuffs

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open HyperellipticQuotientArcLift Set

variable {X : GenusTwo} {h : Hyperelliptic X}

/-- Two incident spokes of an embedded star lift to the two simple
cuffs that meet exactly once at the corresponding Weierstrass point.
This is the pair whose regular neighborhood the G4 argument uses to
obtain a one-holed torus. -/
theorem exists_lifted_cuffs_meeting_once {u v w : Space h}
    (a : BranchArc h u v) (b : BranchArc h u w)
    (hinc : range a.path ∩ range b.path ⊆ {u}) :
    ∃ (c d : SimpleGeodesic X.val) (p : X.val.carrier),
      p ∈ fixedPoints h ∧ project h p = u ∧
      range c.path = project h ⁻¹' range a.path ∧
      range d.path = project h ⁻¹' range b.path ∧
      range c.path ∩ range d.path = {p} := by
  obtain ⟨p, hf, hp₀⟩ := (a.branch_iff 0).mpr (Or.inl rfl)
  have hp : project h p = u := hp₀.trans a.path.source
  obtain ⟨c, hc, _, _, _⟩ := lift_branchArc h a
  obtain ⟨d, hd, _, _, _⟩ := lift_branchArc h b
  refine ⟨c, d, p, hf, hp, hc, hd, ?_⟩
  rw [hc, hd]
  apply Subset.antisymm
  · intro y hy
    have hy' : project h y ∈ range a.path ∩ range b.path := hy
    have he : project h y = u := hinc hy'
    have hfix : h.ι p = p := hf
    exact mem_singleton_iff.mpr
      (((project_eq h p y).mp (hp.trans he.symm)).elim id (fun hEq => hEq.trans hfix))
  · intro y hy
    have hEq : y = p := hy
    subst y
    exact ⟨⟨0, a.path.source.trans hp.symm⟩, ⟨0, b.path.source.trans hp.symm⟩⟩

/-- Cuffs that meet at the branch point lie in the same component of
the complement of any separating cuff disjoint from both traces. -/
theorem lifted_pair_in_component (c d ξ : SimpleGeodesic X.val) {p : X.val.carrier}
    (hp : p ∈ range c.path ∩ range d.path)
    (hc : Disjoint (range c.path) (range ξ.path))
    (hd : Disjoint (range d.path) (range ξ.path)) :
    range c.path ∪ range d.path ⊆ connectedComponentIn (range ξ.path)ᶜ p := by
  have hc' : range c.path ⊆ (range ξ.path)ᶜ := fun _ hz => disjoint_left.mp hc hz
  have hd' : range d.path ⊆ (range ξ.path)ᶜ := fun _ hz => disjoint_left.mp hd hz
  exact union_subset
    ((isPreconnected_range c.path.continuous).subset_connectedComponentIn hp.1 hc')
    ((isPreconnected_range d.path.continuous).subset_connectedComponentIn hp.2 hd')

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4ConstructTorusCuffs
