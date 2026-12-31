/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLiftGerm
import Bolza.ThetaFamily.Symmetry.BisectorRigidity
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionMotionContinuation

open Set Filter Topology
open PaperSkeleton.Model (Surface)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant)
open ThetaFamily.Symmetry.BisectorRigidity (eq_of_dist_eq_on_open)
open AC0070ThetaDistortionLiftGerm (eventually_eq_deck_of_projection)
open scoped UpperHalfPlane

/-- Two native motions whose projections agree on a neighborhood
have equal projections everywhere. -/
theorem projected_motions_eq_of_germ (X : Surface) (A B : ℍ ≃ᵢ ℍ) (z : ℍ)
    (h : X.projection ∘ A =ᶠ[𝓝 z] X.projection ∘ B) :
    X.projection ∘ A = X.projection ∘ B := by
  obtain ⟨k, hk⟩ := eventually_eq_deck_of_projection X A.continuous.continuousAt
    B.continuous.continuousAt h
  let A' := A.trans (k : ℍ ≃ᵢ ℍ)
  obtain ⟨V, hEq, hV, hz⟩ := eventually_nhds_iff.mp hk
  have hNonempty : (A' '' V).Nonempty := ⟨A' z, z, hz, rfl⟩
  have hMotion (x : ℍ) : A' x = B x := by
    apply eq_of_dist_eq_on_open (A'.toHomeomorph.isOpenMap V hV) hNonempty
    rintro _ ⟨v, hv, rfl⟩
    calc
      dist (A' v) (A' x) = dist v x := A'.dist_eq _ _
      _ = dist (B v) (B x) := (B.dist_eq _ _).symm
      _ = dist (A' v) (B x) := congrArg (fun p => dist p (B x)) (hEq v hv).symm
  funext x
  exact (projection_invariant X k (A x)).symm.trans (congrArg X.projection (hMotion x))

/-- A projected isometry germ continues across a preconnected developed
region where a local isometry readout is available at every point. -/
theorem continue_projected_motion (X : Surface) {U : Set ℍ} (hU : IsPreconnected U)
    {F : ℍ → X.carrier} (A : ℍ ≃ᵢ ℍ)
    (hLoc : ∀ x ∈ U, ∃ B : ℍ ≃ᵢ ℍ, F =ᶠ[𝓝 x] X.projection ∘ B)
    {z : ℍ} (hz : z ∈ U) (hSeed : F =ᶠ[𝓝 z] X.projection ∘ A) :
    EqOn F (X.projection ∘ A) U := by
  let V := interior {w | F w = (X.projection ∘ A) w}
  have hzV : z ∈ V := mem_interior_iff_mem_nhds.mpr hSeed
  have hc : closure V ∩ U ⊆ V := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨B, hB⟩ := hLoc x hxU
    obtain ⟨W, hEq, hW, hxW⟩ := eventually_nhds_iff.mp hB
    obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.mp hx W hW hxW
    have hWw : ∀ᶠ y in 𝓝 w, y ∈ W := hW.mem_nhds hwW
    have h₁ : F =ᶠ[𝓝 w] X.projection ∘ B := hWw.mono hEq
    have h₂ : F =ᶠ[𝓝 w] X.projection ∘ A := mem_interior_iff_mem_nhds.mp hwV
    rw [show X.projection ∘ B = X.projection ∘ A from
      projected_motions_eq_of_germ X B A w (h₁.symm.trans h₂)] at hB
    exact mem_interior_iff_mem_nhds.mpr hB
  exact fun _ hx => interior_subset
    (hU.subset_of_closure_inter_subset isOpen_interior ⟨z, hz, hzV⟩ hc hx)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionMotionContinuation
