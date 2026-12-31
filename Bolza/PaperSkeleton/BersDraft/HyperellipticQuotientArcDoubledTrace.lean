/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcLiftTrace
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubleLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubledTrace

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientBranchArc
open Set
open scoped UpperHalfPlane

variable {X : GenusTwo}

private def outgoing (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (t : ℝ), by linarith only [t.property.1], by linarith only [ht]⟩

private def returning (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) : unitInterval :=
  ⟨2 - 2 * (t : ℝ), by linarith only [t.property.2], by linarith only [ht]⟩

private theorem doubled_simple (h : Hyperelliptic X) {u v : Space h} (a : BranchArc h u v)
    {p q : X.val.carrier} (F : Path p q) (hF : ∀ t : unitInterval, project h (F t) = a.path t)
    (D : unitInterval → X.val.carrier)
    (hout : ∀ t ht, D t = F (outgoing t ht))
    (hret : ∀ t ht, D t = h.ι (F (returning t ht))) :
    InjOn D {t | (t : ℝ) < 1} := by
  have proj_out (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
      project h (D t) = a.path (outgoing t ht) := by rw [hout t ht, hF]
  have proj_ret (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
      project h (D t) = a.path (returning t ht) := by rw [hret t ht, project_ι, hF]
  have mixed (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : 1 / 2 ≤ (t : ℝ))
      (ht' : (t : ℝ) < 1) (he : D s = D t) : s = t := by
    have hst := a.injective
      ((proj_out s hs).symm.trans ((congrArg (project h) he).trans (proj_ret t ht)))
    have hfix : F (outgoing s hs) ∈ fixedPoints h := by
      rw [hout s hs, hret t ht, ← hst] at he
      exact he.symm
    have hbranch : a.path (outgoing s hs) ∈ project h '' fixedPoints h :=
      ⟨F _, hfix, hF _⟩
    have heq : 2 * (s : ℝ) = 2 - 2 * (t : ℝ) :=
      congrArg (fun z : unitInterval => z.val) hst
    rcases (a.branch_iff _).1 hbranch with hs0 | hs1
    · have hzero : 2 * (s : ℝ) = 0 := congrArg (fun z : unitInterval => z.val) hs0
      exfalso
      linarith only [hzero, heq, ht']
    · have hone : 2 * (s : ℝ) = 1 := congrArg (fun z : unitInterval => z.val) hs1
      exact Subtype.ext (by linarith only [hone, heq])
  intro s hs t ht he
  have hp := congrArg (project h) he
  by_cases hs' : (s : ℝ) ≤ 1 / 2 <;> by_cases ht' : (t : ℝ) ≤ 1 / 2
  · have e := a.injective ((proj_out s hs').symm.trans (hp.trans (proj_out t ht')))
    have hv : 2 * (s : ℝ) = 2 * (t : ℝ) := congrArg (fun z : unitInterval => z.val) e
    exact Subtype.ext (by linarith only [hv])
  · exact mixed s t hs' (le_of_lt (lt_of_not_ge ht')) ht he
  · exact (mixed t s ht' (le_of_lt (lt_of_not_ge hs')) hs he.symm).symm
  · have e := a.injective ((proj_ret s (le_of_lt (lt_of_not_ge hs'))).symm.trans
      (hp.trans (proj_ret t (le_of_lt (lt_of_not_ge ht')))))
    have hv : 2 - 2 * (s : ℝ) = 2 - 2 * (t : ℝ) := congrArg (fun z : unitInterval => z.val) e
    exact Subtype.ext (by linarith only [hv])

private theorem doubled_trace (h : Hyperelliptic X) {p q : X.val.carrier} (F : Path p q)
    (D : unitInterval → X.val.carrier)
    (hout : ∀ t ht, D t = F (outgoing t ht))
    (hret : ∀ t ht, D t = h.ι (F (returning t ht))) :
    range D = range F ∪ h.ι '' range F := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨_, (hout t ht).symm⟩
    · exact Or.inr ⟨_, mem_range_self _, (hret t (le_of_lt (lt_of_not_ge ht))).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
    · let t : unitInterval :=
        ⟨(s : ℝ) / 2, by linarith only [s.property.1], by linarith only [s.property.2]⟩
      have ht : (t : ℝ) ≤ 1 / 2 := by change (s : ℝ) / 2 ≤ _; linarith only [s.property.2]
      have he : outgoing t ht = s := Subtype.ext (by change 2 * ((s : ℝ) / 2) = s; ring)
      exact ⟨t, (hout t ht).trans (congrArg (fun z => F z) he)⟩
    · let t : unitInterval :=
        ⟨1 - (s : ℝ) / 2, by linarith only [s.property.2], by linarith only [s.property.1]⟩
      have ht : 1 / 2 ≤ (t : ℝ) := by change 1 / 2 ≤ 1 - (s : ℝ) / 2; linarith only [s.property.2]
      have he : returning t ht = s := Subtype.ext (by change 2 - 2 * (1 - (s : ℝ) / 2) = s; ring)
      exact ⟨t, (hret t ht).trans (congrArg (fun z => h.ι (F z)) he)⟩

/-- The doubled period has the full preimage trace and is injective
on the half-open period. -/
theorem branchArc_doubled_trace_and_simple (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) {p q : X.val.carrier} (F : Path p q)
    (hF : ∀ t : unitInterval, project h (F t) = a.path t)
    (G : ℝ → ℍ)
    (hdevelop : ∀ t : unitInterval, X.val.projection (G (a.length * (t : ℝ))) = F t)
    (hper : Function.Periodic (X.val.projection ∘ G) (2 * a.length))
    (hrev : ∀ t : ℝ, h.ι (X.val.projection (G t)) = X.val.projection (G (-t))) :
    let D := fun t : unitInterval => X.val.projection (G (2 * a.length * (t : ℝ)))
    InjOn D {t | (t : ℝ) < 1} ∧ range D = project h ⁻¹' range a.path := by
  let D (t : unitInterval) := X.val.projection (G (2 * a.length * (t : ℝ)))
  have hout (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) : D t = F (outgoing t ht) := by
    have he := hdevelop (outgoing t ht)
    change X.val.projection (G (a.length * (2 * (t : ℝ)))) = _ at he
    change X.val.projection (G (2 * a.length * (t : ℝ))) = _
    rwa [show 2 * a.length * (t : ℝ) = a.length * (2 * (t : ℝ)) by ring]
  have hret (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
      D t = h.ι (F (returning t ht)) := by
    have he := hdevelop (returning t ht)
    change X.val.projection (G (a.length * (2 - 2 * (t : ℝ)))) = _ at he
    rw [← he, hrev]
    have htper := hper (-(a.length * (2 - 2 * (t : ℝ))))
    change X.val.projection (G (-(a.length * (2 - 2 * (t : ℝ))) + 2 * a.length)) =
      X.val.projection (G (-(a.length * (2 - 2 * (t : ℝ))))) at htper
    rw [show -(a.length * (2 - 2 * (t : ℝ))) + 2 * a.length = 2 * a.length * (t : ℝ) by ring] at htper
    exact htper
  exact ⟨doubled_simple h a F hF D hout hret, (doubled_trace h F D hout hret).trans
    (HyperellipticQuotientArcLiftTrace.branchArc_preimage_eq_union h a F hF).symm⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcDoubledTrace
