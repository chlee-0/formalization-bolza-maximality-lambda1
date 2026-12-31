/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientField
import Bolza.SpectralTrace.EigenGradientPatchIntegral
import Bolza.SpectralTrace.EigenGradientTestGradient
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientMixed

open Bundle Filter Function GluedCurve MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart EigenTransportTest
open EigenTransportH1Test EigenGradientChart EigenGradientPatchIntegral EigenGradientField EigenGradientTestGradient
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance sourceCompact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "energy" => ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "smoothGrad" => ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient

theorem mixed_pointwise (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) :
    letI := gR
    ∀ (u : H) (p : Plane) (_ : p ∈ sheet G z),
      density p * @inner ℝ (TangentSpace P (liftPoint G p)) _
        (grad u (liftPoint G p)) (smoothGrad (sourceTest G z φ) (liftPoint G p)) =
      ⟪∇ (φ : Plane → ℝ) p, planarGradient G A z u p⟫_ℝ := by
  letI := gR
  intro u p hp
  let q := liftPoint G p
  let V : TangentSpace P q := grad u q
  let W : TangentSpace P q := smoothGrad (sourceTest G z φ) q
  let D := mfderiv P P (chart G z) q V
  have he : mfderiv P P (chart G z).symm (realCoordinates p) D = V :=
    inverse_derivative_liftPoint G z p hp V
  have hpair : inner ℝ V W = fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm D) :=
    (real_inner_comm (F := TangentSpace P q) W V).trans
      ((congrArg (fun b : B => @inner ℝ (TangentSpace P q) _ W b) he).symm.trans
        (test_coordinate_derivative G z hs φ p hp D))
  calc
    _ = density p * fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm D) :=
      congrArg (density p * ·) hpair
    _ = fderiv ℝ (φ : Plane → ℝ) p (planarGradient G A z u p) :=
      ((fderiv ℝ (φ : Plane → ℝ) p).map_smul (density p) (realCoordinates.symm D)).symm
    _ = _ := (inner_gradient_left).symm

/-- Conformal cancellation for the mixed form with an arbitrary native H¹ first slot. -/
theorem h1Test_energy (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z) :
    letI := gR
    ∀ (u : H) (φ : 𝓓(Ω, ℝ)),
      energy u (h1Test G A z hs φ) =
        ∫ p in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) p, planarGradient G A z u p⟫_ℝ := by
  letI := gR
  intro u φ
  let g := sourceTest G z φ
  let F : Space → ℝ := fun q => @inner ℝ (TangentSpace P q) _ (grad u q) (smoothGrad g q)
  have he : (fun q => @inner ℝ (TangentSpace P q) _ (grad u q) (grad (h1Test G A z hs φ) q))
      =ᵐ[nativeVolume G] F :=
    (h1Test_gradient_ae G A z hs φ).mono fun q hq => congrArg
      (fun v => @inner ℝ (TangentSpace P q) _ (grad u q) v) hq
  have hi := (ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u (h1Test G A z hs φ)).congr he
  have hg := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hg0 := sourceTest_tsupport G z φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  calc
    _ = ∫ q, F q ∂nativeVolume G := integral_congr_ae he
    _ = _ := integral_on_patch G z hs F _ hi.aestronglyMeasurable
      (fun q hq => by
        have hz := smoothGrad_zero G g hg (fun h => hq (hg0 h))
        exact (congrArg (fun v : B => @inner ℝ (TangentSpace P q) _ (grad u q) v) hz).trans
          (inner_zero_right (𝕜 := ℝ) (E := TangentSpace P q) (grad u q)))
      (mixed_pointwise G A z hs φ u)
      (fun p hp => by
        rw [TauCeti.gradient_of_notMem_tsupport (fun h => hp (φ.tsupport_subset h)), inner_zero_left])

end Bolza.SpectralTrace.EigenGradientMixed
