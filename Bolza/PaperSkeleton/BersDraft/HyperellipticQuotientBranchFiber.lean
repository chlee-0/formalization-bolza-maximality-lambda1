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

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchFiber

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open Metric Set

variable {X : GenusTwo}

/-- Each branch value has a unique representative upstairs. -/
theorem branch_value_existsUnique_lift (h : Hyperelliptic X) {u : Space h}
    (hu : u ∈ project h '' fixedPoints h) :
    ∃! p : X.val.carrier, project h p = u := by
  obtain ⟨p, hp, he⟩ := hu
  refine ⟨p, he, fun x hx => ?_⟩
  have hp' : h.ι p = p := hp
  rcases (project_eq h p x).1 (he.trans hx.symm) with e | e
  · exact e
  · exact e.trans hp'

/-- Distances to a fixed representative agree upstairs and downstairs. -/
theorem dist_project_of_fixed (h : Hyperelliptic X) (x p : X.val.carrier)
    (hp : p ∈ fixedPoints h) :
    letI := intrinsicFiniteMetric X.val
    dist (project h x) (project h p) = dist x p := by
  letI := intrinsicFiniteMetric X.val
  have hp' : h.ι p = p := hp
  rw [dist_project, hp', min_self]

/-- A lift is continuous at a point with singleton branch fiber whenever
its projection is continuous there. -/
theorem continuousAt_lift_fixed {A : Type*} [MetricSpace A]
    (h : Hyperelliptic X) (F : A → X.val.carrier) (t : A)
    (ht : F t ∈ fixedPoints h) (hc : ContinuousAt (project h ∘ F) t) :
    ContinuousAt F t := by
  letI := intrinsicFiniteMetric X.val
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [← dist_project_of_fixed h (F s) (F t) ht]
  exact hd hs

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchFiber
