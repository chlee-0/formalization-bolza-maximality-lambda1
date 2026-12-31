/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeGerms
public import Bolza.R2TriangleMap.OrdinaryChart
public import Bolza.R2EOctagonBelyiSide.ConformalComparison

/-! A closed-disc triangle coordinate supplies the conditional genus-zero step and R2.

The construction doubles the closed triangle.
The model identification follows Katok–Nowak, Case D.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.Assembly

open scoped UpperHalfPlane
open Bolza.R2ConformalSphere.ThreeCorners (HasTriangleMap conformalSphere_of_triangleMap)
open Bolza.R2EOctagonBelyiSide.ConformalComparison (R2_of_conformalSphere)
open Bolza.R2TriangleMap.EdgeGerms
open Bolza.R2TriangleMap.OrdinaryChart (mdifferentiableAt_of_pullback)
open Bolza.R2TriangleMap.SectorCases (representatives)
open Bolza.R2TriangleMap.SectorInterior

theorem hasTriangleMap_of_closedDiscCoordinate (h : PlanarInput.HasClosedDiscCoordinate) :
    HasTriangleMap := by
  obtain ⟨e, f, hval, he, hf⟩ := h
  refine ⟨triangleCoordinate e he, (triangleCoordinate e he).continuous,
    triangleCoordinate_injective e he, fun q hq => ?_⟩
  rcases representatives q hq with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
  · exact mdifferentiableAt_of_pullback hq (pullback_mdifferentiableAt_negative e he hval hf hz)
  · apply mdifferentiableAt_of_pullback hq
    rcases hz with hz | hz | hz | hz
    · exact pullback_mdifferentiableAt_positive e he hval hf hz
    · exact pullback_axis (he := he) z hz hval hf
    · exact pullback_radial (he := he) z hz hval hf
    · exact pullback_outer (he := he) z hz hval hf

theorem r2_of_closedDiscCoordinate : PlanarInput.HasClosedDiscCoordinate → BolzaCoverUniqueness.R2 := by
  intro h
  obtain ⟨F⟩ := conformalSphere_of_triangleMap (hasTriangleMap_of_closedDiscCoordinate h)
  exact R2_of_conformalSphere F

end Bolza.R2TriangleMap.Assembly
