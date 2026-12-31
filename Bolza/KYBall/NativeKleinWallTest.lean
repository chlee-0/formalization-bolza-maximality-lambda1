/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinWeakPairing
import Bolza.KYBall.NativeKleinWallPieces
import Bolza.KYBall.NativeTrialTestSupport

/-! The native weak test on a rectangular patch crossing a marked Klein wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeKleinWallTest

open GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinPatch (chart chart_target_subset)
open NativeKleinMetric (point)
open NativeTrialTestSupport (classicalGradient)
open Gap.GroundStateWeak (gradient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "D" => Reference.energy G A

/-- A test supported in the two closed pieces has zero native weak residual
when the local branches have matching differentials at their common wall. -/
theorem weak_across_chart_wall (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    {a m b c h : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hch : c ≤ h)
    (f₁ f₂ η : Plane → ℝ) (hη : ContDiff ℝ 1 η) :
    let C := chart G I z
    let R₁ := Icc ((a,c) : Plane) (m,h)
    let R₂ := Icc ((m,c) : Plane) (b,h)
    R₁ ⊆ C.target → R₂ ⊆ C.target →
    tsupport t ⊆ C.symm '' R₁ ∪ C.symm '' R₂ →
    (∀ p ∈ R₁, ContDiffAt ℝ 2 f₁ p) →
    (∀ p ∈ R₂, ContDiffAt ℝ 2 f₂ p) →
    (∀ y, η (a,y) = 0) → (∀ y, η (b,y) = 0) →
    (∀ x, η (x,c) = 0) → (∀ x, η (x,h) = 0) →
    (∀ y ∈ Icc c h, fderiv ℝ f₁ (m,y) = fderiv ℝ f₂ (m,y)) →
    (∀ᵐ p ∂volume.restrict R₁, (g ∘ point G I) =ᶠ[𝓝 p] f₁) →
    (∀ᵐ p ∂volume.restrict R₂, (g ∘ point G I) =ᶠ[𝓝 p] f₂) →
    (∀ᵐ p ∂volume.restrict (R₁ ∪ R₂), (t ∘ point G I) =ᶠ[𝓝 p] η) →
    (∀ᵐ p ∂volume.restrict R₁, F (C.symm p) = KleinTrialLaplacian.laplacian f₁ p) →
    (∀ᵐ p ∂volume.restrict R₂, F (C.symm p) = KleinTrialLaplacian.laplacian f₂ p) →
    D u v = inner ℝ F (val v) := by
  intro C R₁ R₂ h₁ h₂ hs hf₁ hf₂ hL hR hB hT hWall hG₁ hG₂ hTest hF₁ hF₂
  obtain ⟨hm₁, hs₁, he₁⟩ := NativeKleinWallPieces.compact_piece G I z R₁ isCompact_Icc h₁
  obtain ⟨hm₂, hs₂, he₂⟩ := NativeKleinWallPieces.compact_piece G I z R₂ isCompact_Icc h₂
  have hnull := NativeKleinWallPieces.wall_overlap_null G I z h₁ h₂
  have hη₁ := (Measure.restrict_mono
    (subset_union_left : R₁ ⊆ R₁ ∪ R₂) le_rfl).absolutelyContinuous.ae_le hTest
  have hη₂ := (Measure.restrict_mono
    (subset_union_right : R₂ ⊆ R₁ ∪ R₂) le_rfl).absolutelyContinuous.ae_le hTest
  apply sub_eq_zero.mp
  rw [NativeTrialTestSupport.energy_sub_load_eq_add G A u v F t ht hv hval _ _ hm₂ hnull hs,
    NativeKleinWeakPairing.branch_setIntegral G A I z u v F g t f₁ η hg ht hu hv hval
      _ _ hm₁ hs₁ measurableSet_Icc he₁ hG₁ hη₁ hF₁,
    NativeKleinWeakPairing.branch_setIntegral G A I z u v F g t f₂ η hg ht hu hv hval
      _ _ hm₂ hs₂ measurableSet_Icc he₂ hG₂ hη₂ hF₂]
  exact KleinTrialWall.weak_across_wall ham hmb hch f₁ f₂ η hη
    (fun p hp => chart_target_subset G I z (h₁ hp))
    (fun p hp => chart_target_subset G I z (h₂ hp))
    hf₁ hf₂ hL hR hB hT hWall

end Bolza.KYBall.NativeKleinWallTest

#print axioms Bolza.KYBall.NativeKleinWallTest.weak_across_chart_wall
