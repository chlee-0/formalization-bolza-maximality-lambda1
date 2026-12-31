/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcEndpoints
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDevelop
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubledTrace
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientPeriodicLine
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open HyperellipticQuotientArcEndpoints HyperellipticQuotientArcDevelop
open HyperellipticQuotientArcDoubleLine HyperellipticQuotientArcDoubledTrace
open HyperellipticQuotientPeriodicLine
open Set
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem branchArc_fixed_preimage (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) :
    fixedPoints h ∩ (project h ⁻¹' range a.path) = project h ⁻¹' ({u, v} : Set (Space h)) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨t, ht⟩⟩
    have hb : a.path t ∈ project h '' fixedPoints h := ⟨x, hx, ht.symm⟩
    change project h x ∈ ({u, v} : Set (Space h))
    rw [mem_insert_iff, mem_singleton_iff]
    rcases (a.branch_iff t).1 hb with rfl | rfl
    · exact Or.inl (ht.symm.trans a.path.source)
    · exact Or.inr (ht.symm.trans a.path.target)
  · intro hx
    change project h x ∈ ({u, v} : Set (Space h)) at hx
    rw [mem_insert_iff, mem_singleton_iff] at hx
    have hm : ∃ t : unitInterval, a.path t = project h x ∧ (t = 0 ∨ t = 1) := by
      rcases hx with hu | hv
      · exact ⟨0, a.path.source.trans hu.symm, Or.inl rfl⟩
      · exact ⟨1, a.path.target.trans hv.symm, Or.inr rfl⟩
    obtain ⟨t, ht, hend⟩ := hm
    refine ⟨(project_mem_branch_values h x).1 ?_, ⟨t, ht⟩⟩
    rw [← ht]
    exact (a.branch_iff t).2 hend

private theorem branch_arc_preimage_invariant (h : Hyperelliptic X) (S : Set (Space h)) :
    h.ι '' (project h ⁻¹' S) = project h ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change project h (h.ι y) ∈ S
    rwa [project_ι]
  · intro hx
    refine ⟨h.ι x, ?_, h.ι_invol x⟩
    change project h (h.ι x) ∈ S
    rwa [project_ι]

/-- A branch arc lifts to an invariant essential simple closed geodesic,
with its full preimage trace and twice its length. -/
theorem lift_branchArc (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v) :
    ∃ c : SimpleGeodesic X.val, range c.path = project h ⁻¹' range a.path ∧
      h.ι '' range c.path = range c.path ∧
      fixedPoints h ∩ range c.path = project h ⁻¹' ({u, v} : Set (Space h)) ∧
      c.length = 2 * a.length := by
  obtain ⟨p, q, hp, hq, F, hF⟩ := exists_branchArc_fixed_path h a
  obtain ⟨G, hG, hg⟩ := develop_branchArc_lift h a F hF
  have hG₀ : X.val.projection (G 0) ∈ fixedPoints h := by
    have hz := hg 0
    change X.val.projection (G (a.length * 0)) = F 0 at hz
    have he : X.val.projection (G 0) = p := by
      simpa only [mul_zero, F.source] using hz
    rwa [he]
  have hG₁ : X.val.projection (G a.length) ∈ fixedPoints h := by
    have hz := hg 1
    change X.val.projection (G (a.length * 1)) = F 1 at hz
    have he : X.val.projection (G a.length) = q := by
      simpa only [mul_one, F.target] using hz
    rwa [he]
  obtain ⟨hper, hrev⟩ := double_branch_line_period h G hG a.length hG₀ hG₁
  obtain ⟨hinj, htrace⟩ := branchArc_doubled_trace_and_simple h a F hF G hg hper hrev
  have hper' : Function.Periodic (fun t : ℝ => X.val.projection (G (2 * a.length * t))) 1 := by
    intro t
    exact (congrArg (fun s : ℝ => X.val.projection (G s))
      (show 2 * a.length * (t + 1) = 2 * a.length * t + 2 * a.length by ring)).trans
        (hper (2 * a.length * t))
  obtain ⟨c, hlen, hc⟩ := simpleGeodesic_of_periodic_line X.val G hG (2 * a.length)
    (mul_pos zero_lt_two a.positive) hper' hinj
  have he := hc.trans htrace
  exact ⟨c, he, by rw [he]; exact branch_arc_preimage_invariant h _,
    by rw [he]; exact branchArc_fixed_preimage h a, hlen⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLift
