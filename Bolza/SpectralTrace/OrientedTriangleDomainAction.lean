/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometry
public import Bolza.SpectralTrace.BolzaTriangleGeometryStabilizers
public import Bolza.ThinPartAmbientCharts
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Transport the projective triangle action to the concrete isometry group. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.OrientedTriangleDomainAction

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open BolzaTriangleGeometry (orientedFundamentalPolygon oriented_fundamental_domain
  angle_eight angle_three angle_two)
open BolzaTriangleGeometryMirrors (polygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryStabilizers (native native_move)
open ThinPartAmbientCharts (action)
open TauCeti.UpperHalfPlane (ConvexPolygon)

/-- The equivalence intertwines the two actions on the same upper half-plane. -/
theorem native_smul (g : polygon.triangleGroup) (z : ℍ) :
    letI := action orientedGroup
    native g • z = g • z :=
  native_move g z

theorem oriented_isometricSMul :
    letI := action orientedGroup
    IsIsometricSMul orientedGroup ℍ := by
  letI := action orientedGroup
  exact ⟨fun g => (g : ℍ ≃ᵢ ℍ).isometry⟩

private theorem projective_discrete : DiscreteTopology polygon.triangleGroup :=
  (ConvexPolygon.isCofinite_triangleGroup angle_eight angle_three angle_two).discreteTopology

theorem oriented_countable : Countable orientedGroup := by
  letI := projective_discrete
  exact native.symm.injective.countable

theorem oriented_properlyDiscontinuous :
    letI := action orientedGroup
    ProperlyDiscontinuousSMul orientedGroup ℍ := by
  letI := action orientedGroup
  letI := projective_discrete
  constructor
  intro K L hK hL
  apply ((finite_disjoint_inter_image (Γ := polygon.triangleGroup) (K := K) (L := L)
    hK hL).image native).subset
  rintro g hg
  obtain ⟨k, rfl⟩ := native.surjective g
  refine ⟨k, ?_, rfl⟩
  have he : (fun z : ℍ => native k • z) = (fun z : ℍ => k • z) :=
    funext (native_smul k)
  change ((native k • ·) '' K ∩ L).Nonempty at hg
  change ((k • ·) '' K ∩ L).Nonempty
  rwa [← he]

theorem oriented_measurePreserving (g : orientedGroup) :
    letI := action orientedGroup
    MeasurePreserving (fun w : ℍ => g • w) volume volume := by
  letI := action orientedGroup
  obtain ⟨k, rfl⟩ := native.surjective g
  have he : (fun w : ℍ => native k • w) = (fun w : ℍ => (k : PSL(2, ℝ)) • w) :=
    funext (native_smul k)
  rw [he]
  exact measurePreserving_smul (k : PSL(2, ℝ)) volume

theorem oriented_volume_invariant :
    letI := action orientedGroup
    SMulInvariantMeasure orientedGroup ℍ volume := by
  letI := action orientedGroup
  constructor
  intro g s hs
  have hg := oriented_measurePreserving g
  change (volume : Measure ℍ) ((fun w : ℍ => g • w) ⁻¹' s) = volume s
  rw [← Measure.map_apply hg.measurable hs, hg.map_eq]

/-- Transport the fundamental-domain statement by reindexing the same translates. -/
theorem oriented_isFundamentalDomain :
    letI := action orientedGroup
    IsFundamentalDomain orientedGroup orientedFundamentalPolygon (volume : Measure ℍ) := by
  letI := action orientedGroup
  exact oriented_fundamental_domain.preimage_of_equiv
    (MeasurePreserving.id (volume : Measure ℍ)).quasiMeasurePreserving
    native.bijective (fun g w => native_smul g w)

end Bolza.SpectralTrace.OrientedTriangleDomainAction
