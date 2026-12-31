/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.PlanarDomain
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Planar analytic suppliers for one triangle, stated before doubling and descent. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.PlanarInput

open Metric Set
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2TriangleMap.HalfSector
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)

/-- The ordinary planar Riemann map on the interior of the actual geodesic triangle. -/
def HasInteriorRiemannMap : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f openTriangle ∧ BijOn f openTriangle (ball (0 : ℂ) 1)

/-- A planar Riemann map with its closed-triangle extension. Its analytic condition
concerns only the interior of one triangle in the original planar coordinate. -/
def HasClosedDiscCoordinate : Prop :=
  ∃ (e : positiveHalf ≃ₜ ClosedDisk) (f : ℂ → ℂ),
    (∀ z : positiveHalf, f ((z : ℍ) : ℂ) = (e z : ℂ)) ∧
    (∀ z : positiveHalf, (e z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ)) ∧
    DifferentiableOn ℂ f openTriangle

end Bolza.R2TriangleMap.PlanarInput
