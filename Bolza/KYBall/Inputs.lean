/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.FormPullback
import Bolza.SphereGeneratorAction
import Bolza.Antipodal
import Bolza.NativeRotationCoordinates
import Bolza.TraceQuadSlot

noncomputable section

namespace Bolza.KYBall.Inputs

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ContDiff Manifold BigOperators

/-- The ordered KY frame, with full-H1 representatives of the actual L2 frame. -/
structure Frame (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) where
  phi : Fin 3 → Space → ℝ
  smooth : ∀ i, Reference.Smooth (phi i)
  ortho : Orthonormal ℝ (fun i => Reference.value G A (Reference.lift G A (phi i) (smooth i)))
  span_eq : Submodule.span ℝ
      (Set.range fun i => Reference.value G A (Reference.lift G A (phi i) (smooth i))) =
    BolzaSpectralInput.eigenspace G A
  rotation : ∀ (g : SphereGeneratorAction.Generator) (p : Space) (i : Fin 3),
    phi i (g.homeomorph p) = ∑ j : Fin 3,
      SphereGeneratorAction.matrix g (i + 1) (j + 1) * phi j p
  quarter : ∀ p i, phi i (GlobalQuarter.homeomorph p) =
    NativeQuarterCovariance.frameSign (i + 1) *
      phi (NativeQuarterCovariance.framePerm (i + 1) + 2) p
  odd : ∀ p i, phi i (Antipodal.antipodal p) = -phi i p

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- The native WP-normalized harmonic field at the real coordinate vector.
The third sign in `normalizedDirection` gives KY's `-2z` numerator. -/
def muField (G : Geometry) (i : Fin 3) : WPNativeBeltramiComplex.fields G.rho :=
  T3QuadraticDictionary.field G (T3NativeWPUnits.normalizedDirection G (TraceQuadSlot.e i) 0)

/-- The coefficient of `muField` in the existing selected frame. -/
def mu (G : Geometry) (i : Fin 3) : Space → ℂ :=
  BeltramiEnergy.selected MeasurableFrame.canonicalCover
    (WPNativeBeltramiField.coefficients (muField G i).val)

theorem mu_eq_nativeMu (G : Geometry) (i : Fin 3) :
    mu G i = T3NativeFullEnergy.nativeMu G (TraceQuadSlot.e i) 0 :=
  (T3NativeFullEnergy.nativeMu_field G (TraceQuadSlot.e i) 0).symm

def S (G : Geometry) (p : Space) : ℝ :=
  ∑ i, ‖mu G i p‖ ^ 2

def F (P : Frame G A) (p : Space) : ℝ :=
  ∑ i, P.phi i p ^ 2

def gradPair (G : Geometry) (f g : Space → ℝ) (p : Space) : ℝ :=
  4 * (Reference.gradient G f p * star (Reference.gradient G g p)).re

def gradSquare (P : Frame G A) (p : Space) : ℝ :=
  ∑ i, gradPair G (P.phi i) (P.phi i) p

def Z (P : Frame G A) (i : Fin 3) (p : Space) : ℝ :=
  P.phi (i + 1) p ^ 2 - P.phi (i + 2) p ^ 2

theorem smooth_Z (P : Frame G A) (i : Fin 3) : Reference.Smooth (Z P i) :=
  ((P.smooth (i + 1)).pow 2).sub ((P.smooth (i + 2)).pow 2)

def Q1 (G : Geometry) (nu : Space → ℂ) (f g : Space → ℝ) : ℝ :=
  FormPullback.variation (BolzaSpectralInput.nativeVolume G) nu
    (Reference.gradient G f) (Reference.gradient G g)

def alpha (P : Frame G A) : ℝ :=
  Q1 G (fun p => Complex.I * mu G 2 p) (P.phi 0) (P.phi 1)

def D (P : Frame G A) : ℝ :=
  (2 / 3) * ∫ p, S G p * gradSquare P p ∂BolzaSpectralInput.nativeVolume G

def J (P : Frame G A) : ℝ :=
  (1 / 3) * ∫ p, S G p * F P p ∂BolzaSpectralInput.nativeVolume G

def l2 (G : Geometry) (f : Space → ℝ) : ℝ :=
  Real.sqrt (∫ p, f p ^ 2 ∂BolzaSpectralInput.nativeVolume G)

def NZ (P : Frame G A) (i : Fin 3) : ℝ :=
  ∫ p, Z P i p ^ 2 ∂BolzaSpectralInput.nativeVolume G

def HZ (P : Frame G A) (i : Fin 3) : ℝ :=
  Reference.energy G A (Reference.lift G A (Z P i) (smooth_Z P i))
    (Reference.lift G A (Z P i) (smooth_Z P i))

def bZ (P : Frame G A) (i : Fin 3) : ℝ :=
  Q1 G (mu G i) (P.phi i) (Z P i)

/-- The eight fixed-surface estimates for one ordered frame. -/
structure Bounds (P : Frame G A) : Prop where
  beltrami : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, S G p ≤ 2 * (0.378 : ℝ) ^ 2
  splitting : -2.001 < alpha P ∧ alpha P < -2
  energy : D P < 1.779
  mass : J P < 0.2425
  eigenNorm : l2 G (fun p => F P p - 3 / (4 * Real.pi)) < 0.167
  correctorMass : ∀ i, 0.336 < NZ P i ∧ NZ P i < 0.337
  correctorEnergy : ∀ i, HZ P i < 2.779
  mixed : ∀ i, 1.854 < bZ P i

def KYInputs (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) : Prop :=
  ∃ P : Frame G A, Bounds P

end Bolza.KYBall.Inputs
