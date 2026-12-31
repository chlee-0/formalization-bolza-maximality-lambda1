/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcInterior
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcEndpoints

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientBranchArc HyperellipticQuotientArcInterior
open HyperellipticQuotientBranchFiber
open Set Topology

variable {X : GenusTwo}

private theorem endpoints_of_not_interior (t : unitInterval)
    (ht : (t : ℝ) ∉ Ioo 0 1) : t = 0 ∨ t = 1 := by
  by_cases h0 : (t : ℝ) = 0
  · exact Or.inl (Subtype.ext h0)
  · right
    apply Subtype.ext
    exact le_antisymm t.property.2
      (le_of_not_gt fun h1 => ht ⟨lt_of_le_of_ne t.property.1 (fun e => h0 e.symm), h1⟩)

private def extendLift (f : C(Ioo (0 : ℝ) 1, X.val.carrier)) (p q : X.val.carrier)
    (t : unitInterval) : X.val.carrier :=
  if ht : (t : ℝ) ∈ Ioo 0 1 then f ⟨t.val, ht⟩ else if t = 0 then p else q

private theorem extendLift_zero (f : C(Ioo (0 : ℝ) 1, X.val.carrier)) (p q : X.val.carrier) :
    extendLift f p q 0 = p := by
  unfold extendLift
  have h0 : ((0 : unitInterval) : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => (lt_irrefl (0 : ℝ)) h.1
  rw [dif_neg h0, if_pos rfl]

private theorem extendLift_one (f : C(Ioo (0 : ℝ) 1, X.val.carrier)) (p q : X.val.carrier) :
    extendLift f p q 1 = q := by
  unfold extendLift
  have h1 : ((1 : unitInterval) : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => (lt_irrefl (1 : ℝ)) h.2
  have h10 : (1 : unitInterval) ≠ 0 := fun he =>
    (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun t : unitInterval => t.val) he)
  rw [dif_neg h1, if_neg h10]

private theorem extendLift_continuousOn (f : C(Ioo (0 : ℝ) 1, X.val.carrier)) (p q : X.val.carrier) :
    ContinuousOn (extendLift f p q) ((fun t : unitInterval => t.val) ⁻¹' Ioo (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let U := (fun t : unitInterval => t.val) ⁻¹' Ioo (0 : ℝ) 1
  let e : U → Ioo (0 : ℝ) 1 := fun t => ⟨t.val.val, t.property⟩
  have he : Continuous e := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  apply (f.continuous.comp he).congr
  intro t
  have ht : (t.val : ℝ) ∈ Ioo 0 1 := t.property
  change f ⟨t.val.val, ht⟩ = extendLift f p q t.val
  unfold extendLift
  rw [dif_pos ht]

/-- Extend the regular lift to the specified representatives at its
branch endpoints. Each endpoint has a singleton fiber. -/
theorem exists_lift_branchArc_path (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) {p q : X.val.carrier}
    (hp : p ∈ fixedPoints h) (hq : q ∈ fixedPoints h)
    (hpu : project h p = u) (hqv : project h q = v) :
    ∃ F : Path p q, ∀ t : unitInterval, project h (F t) = a.path t := by
  obtain ⟨f, hf⟩ := exists_branchArc_interior_lift h a
  let F := extendLift f p q
  have h0 : F 0 = p := extendLift_zero f p q
  have h1 : F 1 = q := extendLift_one f p q
  have hproj (t : unitInterval) : project h (F t) = a.path t := by
    by_cases ht : (t : ℝ) ∈ Ioo 0 1
    · have he : F t = f ⟨t.val, ht⟩ := dif_pos ht
      exact (congrArg (project h) he).trans
        ((hf ⟨t.val, ht⟩).trans (congrArg (fun s : unitInterval => a.path s) (Subtype.ext rfl)))
    · rcases endpoints_of_not_interior t ht with rfl | rfl
      · exact (congrArg (project h) h0).trans (hpu.trans a.path.source.symm)
      · exact (congrArg (project h) h1).trans (hqv.trans a.path.target.symm)
  have hcon : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) ∈ Ioo 0 1
    · have hU : IsOpen ((fun s : unitInterval => s.val) ⁻¹' Ioo (0 : ℝ) 1) :=
        isOpen_Ioo.preimage continuous_subtypeVal
      exact (extendLift_continuousOn f p q).continuousAt (hU.mem_nhds ht)
    · apply continuousAt_lift_fixed h F t
      · rcases endpoints_of_not_interior t ht with rfl | rfl
        · rwa [h0]
        · rwa [h1]
      · have he : project h ∘ F = a.path := funext hproj
        rw [he]
        exact a.path.continuous.continuousAt
  exact ⟨⟨⟨F, hcon⟩, h0, h1⟩, hproj⟩

/-- Any branch arc lifts to a path joining its two fixed representatives. -/
theorem exists_branchArc_fixed_path (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) :
    ∃ p q : X.val.carrier, p ∈ fixedPoints h ∧ q ∈ fixedPoints h ∧
      ∃ F : Path p q, ∀ t : unitInterval, project h (F t) = a.path t := by
  have hu := (a.branch_iff 0).2 (Or.inl rfl)
  have hv := (a.branch_iff 1).2 (Or.inr rfl)
  rw [a.path.source] at hu
  rw [a.path.target] at hv
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨q, hq, hqv⟩ := hv
  exact ⟨p, q, hp, hq, exists_lift_branchArc_path h a hp hq hpu hqv⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcEndpoints
