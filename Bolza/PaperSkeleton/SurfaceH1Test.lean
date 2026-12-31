/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceTest
import Bolza.LocalMaximalitySourceSelectedGradient

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceH1Test

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold UpperHalfPlane
open SurfacePatch SurfaceTest SpectralTrace.EigenRegularityCoordinates

variable (G : Surface) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A

/-- The transported compact coordinate test, admitted to the full native H¹ domain. -/
def h1Test (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    H :=
  ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback A
    (ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback A (sourceTest G z φ)
      (sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)))

theorem h1Test_value_ae (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) : val (h1Test G A z hs φ) =ᵐ[μ] sourceTest G z φ := by
  let hg := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  let t := ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback A (sourceTest G z φ) hg
  let w := ThinPartSourceSmooth.value G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback (sourceTest G z φ) hg
  have he : val (h1Test G A z hs φ) = w :=
    (ThinPartSourceOperator.h1Lift_value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback A t).trans
      (ThinPartSourceSmooth.element_value G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo G.pullback A (sourceTest G z φ) hg)
  have hw : val (h1Test G A z hs φ) =ᵐ[μ] w :=
    Filter.EventuallyEq.of_eq (congrArg (fun a : Lp ℝ 2 μ => (a : G.carrier → ℝ)) he)
  exact hw.trans (ThinPartSourceSmooth.value_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback (sourceTest G z φ) hg)

/-- The selected gradient of the lifted test is its smooth gradient almost everywhere. -/
theorem h1Test_gradient_ae (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) : grad (h1Test G A z hs φ) =ᵐ[μ]
      ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (sourceTest G z φ) :=
  LocalMaximalitySourceSelectedGradient.smooth_gradient_ae G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback A (sourceTest G z φ)
    (sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs))
    (h1Test G A z hs φ) (h1Test_value_ae G A z hs φ)

/-- The native L² pairing with the lifted H¹ test in the Euclidean patch. -/
theorem h1Test_mass (v : Lp ℝ 2 μ) (z : ℍ) {Ω : Opens Plane}
    (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    inner ℝ v (val (h1Test G A z hs φ)) =
      ∫ p in (Ω : Set Plane), (1 / height p ^ 2) * coordinateLift (v ∘ G.projection) p * φ p := by
  let w : Lp ℝ 2 μ := val (h1Test G A z hs φ)
  have hw : w =ᵐ[μ] sourceTest G z φ := h1Test_value_ae G A z hs φ
  have hv : AEStronglyMeasurable (v : G.carrier → ℝ) (Model.volume G) := by
    rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo G.pullback]
    exact Lp.aestronglyMeasurable v
  have hmass := sourceTest_mass G hv z Ω hs φ
  rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo G.pullback] at hmass
  calc
    _ = ∫ y, inner ℝ (v y) (w y) ∂μ := L2.inner_def v w
    _ = ∫ y, v y * sourceTest G z φ y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw] with y hy
      simp [hy, RCLike.inner_apply, mul_comm]
    _ = _ := hmass

end Bolza.PaperSkeleton.Model.SurfaceH1Test

#print axioms Bolza.PaperSkeleton.Model.SurfaceH1Test.h1Test_value_ae
#print axioms Bolza.PaperSkeleton.Model.SurfaceH1Test.h1Test_gradient_ae
#print axioms Bolza.PaperSkeleton.Model.SurfaceH1Test.h1Test_mass
