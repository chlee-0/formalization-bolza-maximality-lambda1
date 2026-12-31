/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedMap
public import Bolza.R2ConformalSphere.ManifoldInverse
public import Bolza.R2ConformalSphere.OpenMap
import Bolza.R2EOctagonBelyiSide.Compact

/-! A holomorphic injection supplies the biholomorphism needed for R2. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2ConformalSphere.Biholomorphic

open Filter Function Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient)
open Bolza.R2EOctagonBelyiSide.NormalizedMap (ConformalSphere)
open Bolza.R2ConformalSphere.ChartMap (contMDiffAt_of_eventually_mdifferentiableAt)
open Bolza.R2ConformalSphere.ManifoldInverse (contMDiff_symm)
open Bolza.R2ConformalSphere.OpenMap (isOpenMap_of_mdifferentiable_injective)

local notation "IC" => 𝓘(ℂ)

/-- A bijective holomorphic map of the actual filled triangle quotient to the
Riemann sphere is an analytic diffeomorphism. -/
def conformalSphere_of_holomorphic_bijective (f : TriangleQuotient → OnePoint ℂ)
    (hf : MDifferentiable IC IC f) (hb : Bijective f) : ConformalSphere :=
  let F := (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed
    hf.continuous hf.continuous.isClosedMap
  { toEquiv := F.toEquiv
    contMDiff_toFun := fun _ =>
      contMDiffAt_of_eventually_mdifferentiableAt (Eventually.of_forall hf)
    contMDiff_invFun := contMDiff_symm F hf }

/-- The sphere is connected and the image of this compact source is closed,
so an injective holomorphic map already suffices. -/
def conformalSphere_of_holomorphic_injective (f : TriangleQuotient → OnePoint ℂ)
    (hf : MDifferentiable IC IC f) (hi : Injective f) : ConformalSphere := by
  have ho := isOpenMap_of_mdifferentiable_injective hf hi
  have hc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hr : range f = univ := IsClopen.eq_univ ⟨hc, ho.isOpen_range⟩ (range_nonempty f)
  refine conformalSphere_of_holomorphic_bijective f hf ⟨hi, ?_⟩
  intro y
  change y ∈ range f
  rw [hr]
  exact mem_univ y

end Bolza.R2ConformalSphere.Biholomorphic
