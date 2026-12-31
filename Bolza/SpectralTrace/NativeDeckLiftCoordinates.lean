/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SphereGeneratorAction
public import Bolza.GlobalQuarter
public import Bolza.BranchProjection

/-!
The native maps on the branch sphere of the Bolza curve: the branch
coordinate, the reduced rotation group and the reciprocal
lift. The proofs use the actual glued-chart formulas, including the pole of the
three-cycle.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftCoordinates

open Complex Topology GluedCurve
open BranchProjection (branch branch_first branch_infinity inversion)

def cycleSphere : OnePoint ℂ → OnePoint ℂ := by
  classical
  intro p
  induction p using OnePoint.rec with
  | infty => exact ((-1 : ℂ) : OnePoint ℂ)
  | coe z =>
    exact if z + I = 0 then OnePoint.infty else (((-z + I) / (z + I) : ℂ) : OnePoint ℂ)

theorem reciprocal_branch (p : Space) :
    branch (GlobalReciprocal.homeomorph p) = inversion (branch p) :=
  (BranchProjection.inversion_branch p).symm

theorem negation_branch (p : Space) :
    branch (GlobalNegation.homeomorph p) = OnePoint.map (fun z : ℂ => -z) (branch p) := by
  change branch (GlobalNegation.negation p) = _
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [GlobalNegation.restriction, branch_first, branch_first, OnePoint.map_some] <;> rfl
  · rw [GlobalNegation.fixes_branch_ends.2, branch_infinity, OnePoint.map_infty]

theorem quarter_branch (p : Space) :
    branch (GlobalQuarter.homeomorph p) = OnePoint.map (fun z : ℂ => I * z) (branch p) := by
  change branch (GlobalQuarter.quarter p) = _
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [GlobalQuarter.restriction, branch_first, branch_first, OnePoint.map_some] <;> rfl
  · rw [GlobalQuarter.fixes_infinity, branch_infinity, OnePoint.map_infty]

theorem cycle_branch (p : Space) :
    branch (GlobalCycle.homeomorph p) = cycleSphere (branch p) := by
  classical
  change branch (GlobalCycle.cycle p) = _
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · rw [branch_first]
    change branch (GlobalCycle.cycle (inclusion false a)) =
      if a.val.1 + I = 0 then OnePoint.infty
      else (((-a.val.1 + I) / (a.val.1 + I) : ℂ) : OnePoint ℂ)
    by_cases h : a.val.1 + I = 0
    · rw [if_pos h, SphereGeneratorAction.cycle_pole a h,
        GlobalCycle.exceptional_orbit.2.2, branch_infinity]
    · rw [GlobalCycle.restriction_patch false false a h, branch_first, if_neg h] <;> rfl
  · rw [GlobalCycle.exceptional_orbit.1, branch_first, branch_infinity] <;> rfl

end Bolza.SpectralTrace.NativeDeckLiftCoordinates
