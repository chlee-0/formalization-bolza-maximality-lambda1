/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffArc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffTrace

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientCuffAxis HyperellipticQuotientCuffProjection HyperellipticQuotientCuffArc
open Set

variable {X : GenusTwo}

/-- Rotation through a fixed point preserves the whole cuff trace. -/
theorem cuff_trace_invariant (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    h.ι '' range c.path = range c.path := by
  rw [← range_periodic_cuff c]
  have hmaps : MapsTo h.ι (range c.periodicExtension) (range c.periodicExtension) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨o + -(u - o), ?_⟩
    have he := reflect_cuff h c o ho (u - o)
    rw [show o + (u - o) = u by ring] at he
    exact he.symm
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hmaps hx
  · intro x hx
    exact ⟨h.ι x, hmaps hx, h.ι_invol x⟩

/-- The full preimage of the projected half-cuff is the original cuff. -/
theorem preimage_cuffArc_range (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    project h ⁻¹' range (cuffArc h c o) = range c.path := by
  rw [cuffArc_range h c o ho]
  ext x
  constructor
  · rintro ⟨y, hy, hproj⟩
    rcases (project_eq h y x).1 hproj with rfl | rfl
    · exact hy
    · rw [← cuff_trace_invariant h c o ho]
      exact mem_image_of_mem h.ι hy
  · exact fun hx => mem_image_of_mem (project h) hx

/-- The only fixed points on the cuff are the two half-period endpoints. -/
theorem cuff_trace_fixed (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    fixedPoints h ∩ range c.path =
      {c.periodicExtension o, c.periodicExtension (o + 1 / 2)} := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hf := (cuff_half_fixed_iff h c o ho hhalf).2 (Or.inr rfl)
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    have hq : project h x ∈ range (cuffArc h c o) := by
      rw [cuffArc_range h c o ho]
      exact mem_image_of_mem (project h) hc
    obtain ⟨t, ht⟩ := hq
    have htfix : t = 0 ∨ t = 1 := by
      apply (cuffArc_branch_iff h c o ho t).1
      rw [ht]
      exact mem_image_of_mem (project h) hx
    have horbit (p : X.val.carrier) (hp : p ∈ fixedPoints h)
        (he : project h p = project h x) : x = p := by
      rcases (project_eq h p x).1 he with he' | he'
      · exact he'
      · exact he'.trans hp
    rcases htfix with rfl | rfl
    · apply Set.mem_insert_iff.mpr
      left
      apply horbit _ ho
      have hstart : cuffArc h c o 0 = project h (c.periodicExtension o) := by
        calc
          cuffArc h c o 0 = projectedCuff h c o 0 := (cuffArc h c o).source
          _ = project h (c.periodicExtension o) := by
            change project h (c.periodicExtension (o + 0)) = _
            rw [add_zero]
      exact hstart.symm.trans ht
    · apply Set.mem_insert_iff.mpr
      right
      apply Set.mem_singleton_iff.mpr
      apply horbit _ hf
      have hend : cuffArc h c o 1 = project h (c.periodicExtension (o + 1 / 2)) :=
        (cuffArc h c o).target
      exact hend.symm.trans ht
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · refine ⟨ho, ?_⟩
      rw [← range_periodic_cuff c]
      exact mem_range_self o
    · refine ⟨hf, ?_⟩
      rw [← range_periodic_cuff c]
      exact mem_range_self (o + 1 / 2)

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffTrace
