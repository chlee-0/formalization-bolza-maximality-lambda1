/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRegularCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcInterior

open Model Hyperelliptic HyperellipticQuotientBasic HyperellipticQuotientMetric
open HyperellipticQuotientBranchArc HyperellipticQuotientOpen
open HyperellipticQuotientRegularCover
open Set

variable {X : GenusTwo}

/-- The open interval with its inclusion into the closed parameter interval. -/
def arcInteriorIncl (t : Ioo (0 : ℝ) 1) : unitInterval :=
  ⟨t.val, t.property.1.le, t.property.2.le⟩

theorem arcInteriorIncl_continuous : Continuous arcInteriorIncl :=
  continuous_subtypeVal.subtype_mk _

theorem branchArc_regular_interior {h : Hyperelliptic X} {u v : Space h}
    (a : BranchArc h u v) (t : Ioo (0 : ℝ) 1) :
    a.path (arcInteriorIncl t) ∈ regularValues h := by
  intro ht
  rcases (a.branch_iff (arcInteriorIncl t)).1 ht with h0 | h1
  · have e : t.val = 0 := congrArg (fun s : unitInterval => s.val) h0
    exact t.property.1.ne' e
  · have e : t.val = 1 := congrArg (fun s : unitInterval => s.val) h1
    exact t.property.2.ne e

/-- The branch arc lifts continuously on the regular interval. -/
theorem exists_branchArc_interior_lift (h : Hyperelliptic X) {u v : Space h}
    (a : BranchArc h u v) :
    ∃ F : C(Ioo (0 : ℝ) 1, X.val.carrier),
      ∀ t : Ioo (0 : ℝ) 1, project h (F t) = a.path (arcInteriorIncl t) := by
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  letI arcIntervalContractible : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨t₀.val, t₀.property⟩
  letI arcIntervalLocallyPathConnected : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.locallyPathConnectedSpace
  let f : C(Ioo (0 : ℝ) 1, Space h) :=
    ⟨fun t => a.path (arcInteriorIncl t), a.path.continuous.comp arcInteriorIncl_continuous⟩
  obtain ⟨p, hp⟩ := project_surjective h (f t₀)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := (project_regular_covering h).existsUnique_continuousMap_lifts
    f hp (branchArc_regular_interior a)
  exact ⟨F, fun t => congrFun hF t⟩

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientArcInterior
