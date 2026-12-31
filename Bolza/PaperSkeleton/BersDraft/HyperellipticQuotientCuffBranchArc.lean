/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchArc
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffLength
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffTrace
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchArc

open Model Geodesics Hyperelliptic HyperellipticQuotientBasic
open HyperellipticQuotientBranchArc HyperellipticQuotientCuffAxis
open HyperellipticQuotientCuffProjection HyperellipticQuotientCuffArc
open HyperellipticQuotientCuffLength HyperellipticQuotientCuffTrace
open Set

variable {X : GenusTwo}

/-- A cuff through a branch point supplies an arc from that branch value
to the value at the opposite point of the cuff. -/
def cuffBranchArc (h : Hyperelliptic X) (c : SimpleGeodesic X.val) (o : ℝ)
    (ho : c.periodicExtension o ∈ fixedPoints h) :
    BranchArc h (projectedCuff h c o 0) (projectedCuff h c o (1 / 2)) where
  path := cuffArc h c o
  length := c.length / 2
  positive := half_pos c.positive
  injective := cuffArc_injective h c o ho
  branch_iff := cuffArc_branch_iff h c o ho
  local_distance := cuffArc_local_speed h c o ho

/-- The projected cuff as a branch arc, with trace and length as used
in the G4 argument. -/
theorem branchArc_of_fixed_cuff (h : Hyperelliptic X) (c : SimpleGeodesic X.val)
    (hfixed : (fixedPoints h ∩ range c.path).Nonempty) :
    ∃ (u v : Space h) (a : BranchArc h u v),
      range a.path = project h '' range c.path ∧
      project h ⁻¹' range a.path = range c.path ∧ c.length = 2 * a.length := by
  obtain ⟨x, hx, hc⟩ := hfixed
  rw [← range_periodic_cuff c] at hc
  obtain ⟨o, rfl⟩ := hc
  refine ⟨_, _, cuffBranchArc h c o hx, cuffArc_range h c o hx,
    preimage_cuffArc_range h c o hx, ?_⟩
  change c.length = 2 * (c.length / 2)
  ring

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffBranchArc
