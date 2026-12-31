/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDevelopedLiftFamily
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.MetricPants.LiftedSides
import Mathlib.Topology.Covering.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDevelopedProjection

open Set Topology Filter PaperSkeleton.Model PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.MetricPants.LiftedSides (projection_open)
open G4TorusSidesDevelopedLiftFamily
open scoped UpperHalfPlane

variable {X : Surface}

/-- Projection from a full plane development to the native surface. -/
def nativeProjection (X : Surface) (e : ℍ ≃ₜ ℂ) : ℂ → X.carrier := X.projection ∘ e.symm

theorem nativeProjection_continuous (X : Surface) (e : ℍ ≃ₜ ℂ) :
    Continuous (nativeProjection X e) := (projection_continuous X).comp e.symm.continuous

theorem nativeProjection_open (X : Surface) (e : ℍ ≃ₜ ℂ) :
    IsOpenMap (nativeProjection X e) := (projection_open X).comp e.symm.isOpenMap

theorem nativeProjection_local (X : Surface) (e : ℍ ≃ₜ ℂ) (z : ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn (nativeProjection X e) U := by
  obtain ⟨V, hV, hi⟩ := isLocallyInjective_iff_nhds.mp
    (projection_covering X).isLocalHomeomorph.isLocallyInjective (e.symm z)
  refine ⟨e.symm ⁻¹' interior V, isOpen_interior.preimage e.symm.continuous,
    mem_interior_iff_mem_nhds.mpr hV, ?_⟩
  intro u hu v hv he
  exact e.symm.injective (hi (interior_subset hu) (interior_subset hv) he)

theorem nativeProjection_developedLift (e : ℍ ≃ₜ ℂ) (G : C(ℝ, ℍ)) (k : X.group) :
    nativeProjection X e ∘ developedLift e G k = X.projection ∘ G := by
  funext t
  change X.projection (e.symm (e ((k : ℍ ≃ᵢ ℍ) (G t)))) = X.projection (G t)
  rw [e.symm_apply_apply, projection_invariant]

end Bolza.G4TorusSidesDevelopedProjection
