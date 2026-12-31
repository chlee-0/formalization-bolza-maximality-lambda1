/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.AssemblyOrthogonality
public import Bolza.ThinBalancedCut.AssemblyBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Assembly

open PaperSkeleton.Geodesics
open ThinBalancedCut.AssemblyTrial ThinBalancedCut.AssemblyOrthogonality
open ThinBalancedCut.AssemblyBudget

/-- The balanced-cut estimate on the actual genus-two metric and its full H1 domain.
This supplies the thin-part bound `ThinParts`. -/
theorem thinParts : ThinParts := by
  intro X c hcut
  obtain ⟨u⟩ := trial X c false
  obtain ⟨v⟩ := trial X c true
  have hu := side_budget X c hcut false u
  have hv := side_budget X c hcut true v
  exact (Rayleigh.two_function_bound X.val
    (ThinPartAmbientL2.canonicalCover X.val.group X.val.disjoint)
    u.h1 v.h1 hu.1 hv.1 (scalar_cross_zero u v) (dirichlet_cross_zero u v)).trans
    (max_le hu.2 hv.2)

end Bolza.ThinBalancedCut.Assembly

#print axioms Bolza.ThinBalancedCut.Assembly.thinParts
