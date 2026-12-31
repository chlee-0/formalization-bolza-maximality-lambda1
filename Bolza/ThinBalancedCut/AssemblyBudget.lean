/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.AssemblyTrial
public import Bolza.ThinBalancedCut.NormalCover
public import Bolza.ThinBalancedCut.Numeric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.AssemblyBudget

open Bundle MeasureTheory
open scoped Manifold InnerProductSpace BigOperators
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.Constants
open ThinBalancedCut.AssemblyTrial ThinPartFermi

local notation "P" => 𝓘(ℝ, Plane)

private theorem width_pos : 0 < Numeric.width := by norm_num [Numeric.width]

private theorem diagonal_eq (X : GenusTwo) (c : BalancedCut X.val) (b : Bool)
    (u : Trial c b) :
    sourceDirichlet X.val u.h1 u.h1 =
      ∫ y, @norm (TangentSpace P y) _ (u.gradient y) ^ 2 ∂PaperSkeleton.Model.volume X.val := by
  rw [dirichlet_eq u u]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    @real_inner_self_eq_norm_sq (TangentSpace P y) _ _ (u.gradient y))

private theorem mass_lower (X : GenusTwo) (c : BalancedCut X.val) (b : Bool)
    (u : Trial c b) :
    2 * Real.pi - c.total * Integrals.deficit Numeric.width ≤ ‖sourceValue X.val u.h1‖ ^ 2 := by
  rw [u.norm_eq]
  exact Mass.sideTrialLp_mass_lower c b Numeric.width width_pos (NormalCover.side_area_bound X c b)

private theorem energy_upper (X : GenusTwo) (c : BalancedCut X.val) (b : Bool)
    (u : Trial c b) :
    sourceDirichlet X.val u.h1 u.h1 ≤ c.total * Integrals.energy Numeric.width := by
  rw [diagonal_eq X c b u]
  exact Mass.side_energy_upper c b Numeric.width width_pos (NormalCover.side_area_bound X c b)
    _ (energy_integrable u) u.gradient_bound

private theorem energy_nonneg (X : GenusTwo) (c : BalancedCut X.val) (b : Bool)
    (u : Trial c b) :
    0 ≤ sourceDirichlet X.val u.h1 u.h1 := by
  rw [diagonal_eq X c b u]
  exact integral_nonneg (fun y => sq_nonneg (@norm (TangentSpace P y) _ (u.gradient y)))

/-- At the prescribed width and length cap, each admitted trial has positive mass
and its diagonal Rayleigh quotient satisfies the manuscript's upper bound. -/
theorem side_budget (X : GenusTwo) (c : BalancedCut X.val) (hcut : c.total ≤ cutLength)
    (b : Bool) (u : Trial c b) :
    0 < ‖sourceValue X.val u.h1‖ ^ 2 ∧
      sourceDirichlet X.val u.h1 u.h1 / ‖sourceValue X.val u.h1‖ ^ 2 ≤ cutBound := by
  have htotal : 0 ≤ c.total := by
    unfold BalancedCut.total
    exact Finset.sum_nonneg (fun i _ => (c.curves i).positive.le)
  exact Numeric.rayleigh_budget htotal hcut (energy_nonneg X c b u)
    (energy_upper X c b u) (mass_lower X c b u)

end Bolza.ThinBalancedCut.AssemblyBudget
