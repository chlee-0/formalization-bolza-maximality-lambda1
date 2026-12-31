/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometrySignature
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-! The fundamental double of the triangle is compact and measurable. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.OrientedTriangleDomainPolygon

open Metric MeasureTheory
open scoped UpperHalfPlane
open TauCeti.UpperHalfPlane (geodesicReflection)
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryChamber (chamber)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometrySignature (orientedFundamentalPolygon_eq_union)

theorem oriented_isCompact : IsCompact orientedFundamentalPolygon := by
  have hcarrier : IsCompact polygon.carrier := by
    rw [chamber.carrier_toConvexPolygon]
    exact chamber.isCompact_carrier
  rw [orientedFundamentalPolygon_eq_union]
  exact hcarrier.union (hcarrier.image (geodesicReflection (polygon.sideGeodesic 0)).continuous)

theorem oriented_measurableSet : MeasurableSet orientedFundamentalPolygon :=
  oriented_isCompact.isClosed.measurableSet

theorem oriented_bounded (o : ℍ) : ∃ B : ℝ, ∀ w ∈ orientedFundamentalPolygon, dist o w ≤ B := by
  obtain ⟨B, _, hB⟩ := oriented_isCompact.isBounded.subset_closedBall_lt 0 o
  exact ⟨B, fun w hw => (dist_comm o w).trans_le (mem_closedBall.mp (hB hw))⟩

end Bolza.SpectralTrace.OrientedTriangleDomainPolygon
