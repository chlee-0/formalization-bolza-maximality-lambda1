/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.HemisphereFibers

/-! The coarse triangle quotient is the topological sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TriangleSphere

open Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient)
open Bolza.R2EOctagonBelyiSide.Hemisphere (point point_continuous)
open Bolza.R2EOctagonBelyiSide.HemisphereFibers
open Bolza.R2EOctagonBelyiSide.SectorQuotient (sectorProjection sectorProjection_quotient)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.SphereMarking (Sphere lineHomeomorph)

def sectorSphere : C(doubledSector, Sphere) := ⟨point, point_continuous⟩

theorem sectorSphere_factors : Function.FactorsThrough sectorSphere sectorProjection :=
  fun _ _ h => (point_eq_iff_projection_eq _ _).mpr h

abbrev sectorProjectionMap : C(doubledSector, TriangleQuotient) :=
  ⟨sectorProjection, sectorProjection_quotient.continuous⟩

def quotientSphere : C(TriangleQuotient, Sphere) :=
  IsQuotientMap.lift (f := sectorProjectionMap) sectorProjection_quotient
    sectorSphere sectorSphere_factors

@[simp] theorem quotientSphere_projection (z : doubledSector) :
    quotientSphere (sectorProjection z) = point z := by
  have he := IsQuotientMap.lift_comp (f := sectorProjectionMap)
    sectorProjection_quotient sectorSphere sectorSphere_factors
  exact congrArg (fun f : C(doubledSector, Sphere) => f z) he

theorem quotientSphere_bijective : Function.Bijective quotientSphere := by
  constructor
  · intro x y he
    obtain ⟨z, rfl⟩ := sectorProjection_quotient.surjective x
    obtain ⟨w, rfl⟩ := sectorProjection_quotient.surjective y
    exact (point_eq_iff_projection_eq z w).mp
      (by simpa only [quotientSphere_projection] using he)
  · intro q
    obtain ⟨z, rfl⟩ := point_surjective q
    exact ⟨sectorProjection z, quotientSphere_projection z⟩

def triangleSphereHomeomorph : TriangleQuotient ≃ₜ Sphere :=
  (Equiv.ofBijective quotientSphere quotientSphere_bijective).toHomeomorphOfContinuousClosed
    quotientSphere.continuous quotientSphere.continuous.isClosedMap

def triangleOnePointHomeomorph : TriangleQuotient ≃ₜ OnePoint ℂ :=
  triangleSphereHomeomorph.trans lineHomeomorph.symm

end Bolza.R2EOctagonBelyiSide.TriangleSphere
