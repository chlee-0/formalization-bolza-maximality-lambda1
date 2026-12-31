/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftTrace

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open Set

variable {X : GenusTwo}

theorem branchArc_lift_injective (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v)
    {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t) :
    Function.Injective F := by
  intro s t he
  exact a.injective ((hF s).symm.trans ((congrArg (project h) he).trans (hF t)))

/-- Doubling the lifted trace with its involution image gives exactly the
full preimage of the branch arc. -/
theorem branchArc_preimage_eq_union (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v)
    {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t) :
    project h ⁻¹' range a.path = range F ∪ h.ι '' range F := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    rcases (project_eq h (F t) x).1 ((hF t).trans ht) with rfl | rfl
    · exact Or.inl (mem_range_self t)
    · exact Or.inr (mem_image_of_mem h.ι (mem_range_self t))
  · rintro (⟨t, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩)
    · exact ⟨t, (hF t).symm⟩
    · exact ⟨t, ((project_ι h (F t)).trans (hF t)).symm⟩

/-- The two lifted halves meet only at their fixed endpoints. -/
theorem branchArc_lift_halves_inter (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v)
    {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t)
    (hp : p ∈ fixedPoints h) (hq : q ∈ fixedPoints h) :
    range F ∩ h.ι '' range F = {p, q} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, _, ⟨t, rfl⟩, ht⟩
    have hts : t = s := by
      apply a.injective
      calc
        a.path t = project h (F t) := (hF t).symm
        _ = project h (h.ι (F t)) := (project_ι h (F t)).symm
        _ = project h (F s) := congrArg (project h) (ht.trans hs.symm)
        _ = a.path s := hF s
    subst t
    have hfix : F s ∈ fixedPoints h := ht.trans hs.symm
    have hbranch : a.path s ∈ project h '' fixedPoints h := ⟨F s, hfix, hF s⟩
    rw [mem_insert_iff, mem_singleton_iff]
    rcases (a.branch_iff s).1 hbranch with rfl | rfl
    · exact Or.inl (hs.symm.trans F.source)
    · exact Or.inr (hs.symm.trans F.target)
  · rw [mem_insert_iff, mem_singleton_iff]
    rintro (hxp | hxq)
    · rw [hxp]
      exact ⟨⟨0, F.source⟩, p, ⟨0, F.source⟩, hp⟩
    · rw [hxq]
      exact ⟨⟨1, F.target⟩, q, ⟨1, F.target⟩, hq⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftTrace
