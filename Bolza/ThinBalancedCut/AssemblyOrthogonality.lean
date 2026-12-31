/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.AssemblyTrial
public import Bolza.ThinBalancedCut.Rayleigh

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.AssemblyOrthogonality

open Bundle MeasureTheory Filter
open scoped Manifold InnerProductSpace
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.AssemblyTrial ThinPartFermi

local notation "P" => 𝓘(ℝ, Plane)

/-- The L2 cross term vanishes by the disjointness of the two scalar profiles. -/
theorem scalar_cross_zero {X : Surface} {c : BalancedCut X}
    (u : Trial c false) (v : Trial c true) :
    ⟪sourceValue X u.h1, sourceValue X v.h1⟫_ℝ = 0 := by
  apply Rayleigh.scalar_cross_zero
  filter_upwards [u.value_ae, v.value_ae] with y h₀ h₁
  rcases Distance.sideTrial_disjoint c (373 / 500 : ℝ) y with hz | hz
  · exact Or.inl (h₀.trans hz)
  · exact Or.inr (h₁.trans hz)

/-- The Dirichlet cross term vanishes by the off-side identities for both gradients. -/
theorem dirichlet_cross_zero {X : Surface} {c : BalancedCut X}
    (u : Trial c false) (v : Trial c true) :
    sourceDirichlet X u.h1 v.h1 = 0 := by
  classical
  rw [dirichlet_eq u v]
  calc
    _ = ∫ _ : X.carrier, (0 : ℝ) ∂PaperSkeleton.Model.volume X := by
      apply integral_congr_ae
      filter_upwards [u.gradient_zero, v.gradient_zero] with y h₀ h₁
      change @inner ℝ (TangentSpace P y) _ (u.gradient y) (v.gradient y) = 0
      by_cases hy : y ∈ c.side false
      · have hy' : y ∉ c.side true := fun h => Set.disjoint_left.mp c.sides_disjoint hy h
        have hz : (v.gradient y : TangentSpace P y) = 0 := h₁ hy'
        rw [hz]
        exact @inner_zero_right ℝ (TangentSpace P y) _ _ _ (u.gradient y)
      · have hz : (u.gradient y : TangentSpace P y) = 0 := h₀ hy
        rw [hz]
        exact @inner_zero_left ℝ (TangentSpace P y) _ _ _ (v.gradient y)
    _ = _ := integral_zero _ _

end Bolza.ThinBalancedCut.AssemblyOrthogonality
