/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2ConformalSphere.Biholomorphic

/-! The construction of the doubled-triangle coordinate can leave the three corners to
removability in the filled atlas. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2ConformalSphere.ThreeCorners

open Filter Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient pTriangle)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (ConformalSphere)
open Bolza.R2EOctagonBelyiSide.Points (center midpoint)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open Bolza.R2EOctagonBelyiSide.RemovableComparison (contMDiff_of_finite_exceptional)
open Bolza.R2ConformalSphere.ChartMap (contMDiffAt_of_eventually_mdifferentiableAt)
open Bolza.R2ConformalSphere.Biholomorphic (conformalSphere_of_holomorphic_injective)

local notation "IC" => 𝓘(ℂ)

/-- The only allowed exceptional points are the images of the actual triangle vertices. -/
def corners : Set TriangleQuotient :=
  {pTriangle center, pTriangle midpoint, pTriangle vertex}

private theorem corners_finite : corners.Finite := by
  unfold corners
  exact ((finite_singleton _).insert _).insert _

/-- The remaining analytic input: a continuous injection whose ordinary and edge germs
are holomorphic in the quotient atlas. -/
def HasTriangleMap : Prop :=
  ∃ f : TriangleQuotient → OnePoint ℂ, Continuous f ∧ Function.Injective f ∧
    ∀ x ∉ corners, MDifferentiableAt IC IC f x

theorem conformalSphere_of_triangleMap (h : HasTriangleMap) : Nonempty ConformalSphere := by
  obtain ⟨f, hc, hi, hf⟩ := h
  have ha : ContMDiff IC IC ω f := by
    refine contMDiff_of_finite_exceptional hc corners_finite fun x hx => ?_
    have hnear : ∀ᶠ z in 𝓝 x, z ∉ corners :=
      corners_finite.isClosed.isOpen_compl.mem_nhds hx
    exact contMDiffAt_of_eventually_mdifferentiableAt
      (hnear.mono fun z hz => hf z hz)
  exact ⟨conformalSphere_of_holomorphic_injective f (ha.mdifferentiable (by simp)) hi⟩

end Bolza.R2ConformalSphere.ThreeCorners
