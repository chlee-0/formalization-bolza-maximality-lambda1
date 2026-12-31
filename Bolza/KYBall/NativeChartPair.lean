/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Gap.GroundStateWeak
import Bolza.SpectralTrace.EigenGradientField

/-! The native energy pairing in the actual upper-half-plane sheet. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeChartPair

open Bundle GluedCurve
open scoped Bundle InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenRegularityCoordinates (Plane)
open SpectralTrace.EigenTransportChart (sheet)
open SpectralTrace.EigenGradientChart (chart density liftPoint realCoordinates)
open SpectralTrace.EigenGradientField (planarGradient planarGradient_pair inverse_derivative_liftPoint)
open Gap.GroundStateWeak (gradient pairing)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The Euclidean inner product of the two planar gradients equals
the native pairing times the volume density of the same sheet. -/
theorem pairing_eq (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u v : Reference.H1 G A) (z : ℍ) (p : Plane) (hp : p ∈ sheet G z) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    inner ℝ (planarGradient G A z u p) (planarGradient G A z v p) =
      density p * pairing G A u v (liftPoint G p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let q := liftPoint G p
  let D : ThinPartFermi.Plane →L[ℝ] ThinPartFermi.Plane := mfderiv P P (chart G z).symm (realCoordinates p)
  let W : ThinPartFermi.Plane := mfderiv P P (chart G z) q (gradient G A v q)
  have hcoords : realCoordinates (planarGradient G A z v p) = density p • W := by
    change realCoordinates (density p • realCoordinates.symm W) = _
    exact (realCoordinates.map_smul _ _).trans
      (congrArg (density p • ·) (realCoordinates.apply_symm_apply W))
  have hfield : D W = gradient G A v q :=
    inverse_derivative_liftPoint G z p hp _
  rw [planarGradient_pair G A z u p hp, hcoords]
  change @inner ℝ (TangentSpace P q) _ (gradient G A u q)
    (D (density p • W)) = density p * _
  have hD : D (density p • W) = density p • gradient G A v q :=
    (D.map_smul _ _).trans (congrArg (density p • ·) hfield)
  rw [hD]
  exact real_inner_smul_right (F := TangentSpace P q) _ _ _

end Bolza.KYBall.NativeChartPair

#print axioms Bolza.KYBall.NativeChartPair.pairing_eq
