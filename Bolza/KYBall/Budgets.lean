/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.KYBall.WeightedTrace
import Bolza.SphereMarking

noncomputable section

namespace Bolza.KYBall.Budgets

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped BigOperators

abbrev Triple := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def O (y : Triple) : Mat :=
  !![0, y 2, y 1; y 2, 0, y 0; y 1, y 0, 0]

def U (e : Triple) : Mat := (Real.sqrt 3 / 2) • O e
def W (e : Triple) : Mat := 1 + U e

def euclideanNorm (x : Triple) : ℝ := Real.sqrt (TraceQuadSlot.sq x)
def quad (W : Mat) (x : Triple) : ℝ := ∑ i, ∑ j, W i j * x i * x j
def dot (e y : Triple) : ℝ := ∑ i, e i * y i
def h (x e : Triple) : ℝ := TraceQuadSlot.sq x - quad (U e) x / 2

def chosen (t : ℝ) (y : Triple) : Triple :=
  if euclideanNorm y ≤ 5 * t ^ 2 / 6 then 0 else (euclideanNorm y)⁻¹ • y

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

def trial (P : Inputs.Frame G A) (x : Triple) : Fin 3 → Reference.H1 G A :=
  fun i => Reference.lift G A (P.phi i) (P.smooth i) -
    x i • Reference.lift G A (Inputs.Z P i) (Inputs.smooth_Z P i)

def B (P : Inputs.Frame G A) (x y : Triple) : Mat :=
  fun i j => Inputs.Q1 G (T3NativeFullEnergy.nativeMu G x y) (P.phi i) (P.phi j)

def traceB (P : Inputs.Frame G A) (x y e : Triple) : ℝ :=
  ∑ i, ∑ j, W e i j * B P x y i j

def phiSquare (P : Inputs.Frame G A) (e : Triple) (p : Space) : ℝ :=
  quad (W e) (fun i => P.phi i p)

def energyLeading (P : Inputs.Frame G A) (x y e : Triple) : ℝ :=
  2 * ∫ p, Surface.w G x y p * (∑ i, ∑ j, W e i j *
    Inputs.gradPair G (P.phi i) (P.phi j) p) ∂BolzaSpectralInput.nativeVolume G

def round (p : Space) (i : Fin 3) : ℝ := (SphereMarking.surface p).val i

def beta (P : Inputs.Frame G A) : ℝ :=
  -(∫ p, Inputs.S G p * round p 0 * round p 1 *
    (2 * Inputs.gradPair G (P.phi 0) (P.phi 1) p + 3 * P.phi 0 p * P.phi 1 p)
      ∂BolzaSpectralInput.nativeVolume G)

def leading (P : Inputs.Frame G A) : ℝ := Inputs.D P + 3 * Inputs.J P

def w0 (G : Geometry) (x y : Triple) (t : ℝ) (p : Space) : ℝ :=
  Surface.w G x y p - t ^ 2 / (4 * Real.pi)

def massLeading (P : Inputs.Frame G A) (x y e : Triple) (t : ℝ) : ℝ :=
  3 * ∫ p, w0 G x y t p * phiSquare P e p ∂BolzaSpectralInput.nativeVolume G

variable {x y : Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
  {m : MemberCover G x y hS hs}

def c (G : Geometry) (x y : Triple) : ℝ := 1 - Statement.k G x y ^ 2

def trialMass (forms : Surface.Forms A m) (P : Inputs.Frame G A) (e : Triple) : ℝ :=
  WeightedTrace.pair (W e) (SchurMass.form forms.mass (Reference.one G A)) (trial P x)

def trialEnergy (forms : Surface.Forms A m) (P : Inputs.Frame G A) (e : Triple) : ℝ :=
  WeightedTrace.pair (W e) forms.Q (trial P x)

def trialRefMass (P : Inputs.Frame G A) (x e : Triple) : ℝ :=
  WeightedTrace.pair (W e) (Reference.mass G A) (trial P x)

def InnerEnergy (forms : Surface.Forms A m) (P : Inputs.Frame G A) (t : ℝ) : Prop :=
  ∀ e : Triple, euclideanNorm e ≤ 1 →
    c G x y * (trialEnergy forms P e - BolzaSpectralInput.lambdaB G A * trialRefMass P x e) ≤
      c G x y * traceB P x y e + energyLeading P x y e -
        (2.218 - 1.17 * t ^ 2) * h x e +
        (0.35 * euclideanNorm y + 0.59 * euclideanNorm e) * t ^ 2

def AreaResponse (m : MemberCover G x y hS hs) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (t : ℝ) : Prop :=
  c G x y * Inputs.l2 G (Surface.d m) ≤ Inputs.l2 G (w0 G x y t) ∧
    Inputs.l2 G (w0 G x y t) < 0.315 * t ^ 2 ∧
    Inputs.l2 G (fun p => c G x y * BolzaSpectralInput.lambdaB G A * Surface.d m p +
      3 * w0 G x y t p) ≤ 0.85 * Inputs.l2 G (w0 G x y t)

def InnerMass (forms : Surface.Forms A m) (P : Inputs.Frame G A) (t : ℝ) : Prop :=
  ∀ e : Triple, euclideanNorm e ≤ 1 →
    c G x y * BolzaSpectralInput.lambdaB G A * (trialRefMass P x e - trialMass forms P e) ≤
      massLeading P x y e t + (0.081 + 0.38 * t ^ 2 + 0.47 * euclideanNorm e) * t ^ 2

def WeightedLeading (P : Inputs.Frame G A) (x y : Triple) (t : ℝ) : Prop :=
  ∀ e : Triple, euclideanNorm e ≤ 1 →
    energyLeading P x y e + massLeading P x y e t =
      (leading P - 9 / (4 * Real.pi)) * t ^ 2 + beta P * (quad (U e) x + quad (U e) y)

def BetaBounds (P : Inputs.Frame G A) : Prop :=
  -(leading P) / 2 ≤ beta P ∧ beta P ≤ leading P / 4

def SplitTrace (P : Inputs.Frame G A) (x y : Triple) : Prop :=
  ∀ e : Triple, traceB P x y e = Real.sqrt 3 * Inputs.alpha P * dot e y

def WeightAdmission (forms : Surface.Forms A m) (P : Inputs.Frame G A) : Prop :=
  ∀ e : Triple, euclideanNorm e ≤ 1 →
    (W e).PosSemidef ∧ (W e).trace = 3 ∧
      0 < trialMass forms P e ∧ c G x y * trialMass forms P e ≤ 3.05

end Bolza.KYBall.Budgets
