/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.PaperSkeleton.Straightening.Simplicity

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLiftGerm

open Set Filter
open PaperSkeleton.Model (Surface)
open PaperSkeleton.ClosedGeodesicsLoops (projection_invariant projection_local_distance)
open PaperSkeleton.Straightening.Simplicity (projection_eq_iff_deck)
open scoped UpperHalfPlane Topology

/-- Agreement of two native projected germs fixes a single deck motion
relating their lifts near the base point. -/
theorem eventually_eq_deck_of_projection {M : Type*} [TopologicalSpace M]
    (X : Surface) {f g : M → ℍ} {x : M}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : X.projection ∘ f =ᶠ[𝓝 x] X.projection ∘ g) :
    ∃ k : X.group, (fun u => (k : ℍ ≃ᵢ ℍ) (f u)) =ᶠ[𝓝 x] g := by
  have hx : X.projection (f x) = X.projection (g x) := h.self_of_nhds
  obtain ⟨k, hk⟩ := (projection_eq_iff_deck X _ _).mp hx
  obtain ⟨r, hr, hDist⟩ := projection_local_distance X (g x)
  have hBall : Metric.ball (g x) r ∈ 𝓝 (g x) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hkf : ContinuousAt (fun u => (k : ℍ ≃ᵢ ℍ) (f u)) x :=
    (k : ℍ ≃ᵢ ℍ).continuous.continuousAt.comp hf
  refine ⟨k, ?_⟩
  have hAt : Metric.ball (g x) r ∈ 𝓝 ((k : ℍ ≃ᵢ ℍ) (f x)) := by
    rw [hk]
    exact hBall
  have h₁ : ∀ᶠ u in 𝓝 x, (k : ℍ ≃ᵢ ℍ) (f u) ∈ Metric.ball (g x) r := hkf hAt
  have h₂ : ∀ᶠ u in 𝓝 x, g u ∈ Metric.ball (g x) r := hg hBall
  filter_upwards [h, h₁, h₂] with u hu hku hgu
  have hp : X.projection ((k : ℍ ≃ᵢ ℍ) (f u)) = X.projection (g u) :=
    (projection_invariant X k (f u)).trans hu
  have hzero := hDist ((k : ℍ ≃ᵢ ℍ) (f u)) hku (g u) hgu
  rw [hp] at hzero
  have hSelf := (hDist (g u) hgu (g u) hgu).trans (edist_self (g u))
  exact edist_eq_zero.mp (hzero.symm.trans hSelf)

/-- When a projected twist has the specified local Fermi expression,
the one chosen native twist lift has that formula up to a fixed deck
motion in the target. -/
theorem twist_lift_germ {M : Type*} [TopologicalSpace M]
    (X Y : Surface) (T : ℍ ≃ₜ ℍ) {S : X.carrier → Y.carrier}
    (hT : ∀ z, Y.projection (T z) = S (X.projection z))
    {f g : M → ℍ} {x : M} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hChart : S ∘ X.projection ∘ f =ᶠ[𝓝 x] Y.projection ∘ g) :
    ∃ k : Y.group, (fun u => (k : ℍ ≃ᵢ ℍ) (T (f u))) =ᶠ[𝓝 x] g := by
  have h : Y.projection ∘ (T ∘ f) =ᶠ[𝓝 x] Y.projection ∘ g := by
    filter_upwards [hChart] with u hu
    exact (hT (f u)).trans hu
  exact eventually_eq_deck_of_projection Y (T.continuous.continuousAt.comp hf) hg h

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionLiftGerm
