/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassIdentity
import Bolza.KYBall.MassPointwise
import Bolza.KYBall.MassIntegral

noncomputable section

namespace Bolza.KYBall.MassFields

open GluedCurve MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open scoped BigOperators ENNReal ContDiff Manifold
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

abbrev vol (G : Geometry) := BolzaSpectralInput.nativeVolume G
abbrev area : ℝ := 4 * Real.pi

def phi (P : Inputs.Frame G A) (p : Space) : Budgets.Triple := fun i => P.phi i p
def u (P : Inputs.Frame G A) (x : Budgets.Triple) (p : Space) : Budgets.Triple :=
  fun i => -(x i) * Inputs.Z P i p
def F0 (P : Inputs.Frame G A) (p : Space) : ℝ := Inputs.F P p - 3 / area
def phiU (P : Inputs.Frame G A) (e : Budgets.Triple) (p : Space) : ℝ :=
  Budgets.quad (Budgets.U e) (phi P p)
def diagMix (P : Inputs.Frame G A) (x : Budgets.Triple) (p : Space) : ℝ :=
  2 * Budgets.dot (phi P p) (u P x p)
def offMix (P : Inputs.Frame G A) (x e : Budgets.Triple) (p : Space) : ℝ :=
  2 * MassPointwise.pair (Budgets.U e) (phi P p) (u P x p)
def f (P : Inputs.Frame G A) (x e : Budgets.Triple) (p : Space) : ℝ :=
  F0 P p + phiU P e p + diagMix P x p
def uq (P : Inputs.Frame G A) (x e : Budgets.Triple) (p : Space) : ℝ :=
  Budgets.quad (Budgets.W e) (u P x p)

def wPlus (G : Geometry) (x y : Budgets.Triple) (p : Space) : ℝ :=
  (Surface.w G x y p + Surface.w G x y (Antipodal.antipodal p)) / 2
def wMinus (G : Geometry) (x y : Budgets.Triple) (p : Space) : ℝ :=
  (Surface.w G x y p - Surface.w G x y (Antipodal.antipodal p)) / 2

/-- The harmonic L2 normalization. -/
def HarmonicMass (G : Geometry) (x y : Budgets.Triple) (t : ℝ) : Prop :=
  (∫ p, Surface.w G x y p ∂vol G) = t ^ 2

/-- The actual-member readout of the KY even density cap,
with the round contraction bounded by r. -/
def EvenDensityCap (G : Geometry) (x y : Budgets.Triple) (t : ℝ) : Prop :=
  ∀ᵐ p ∂vol G, wPlus G x y p ≤ Inputs.S G p * t ^ 2 / 2

/-- The sign-change orthogonality of KY. -/
def EvenSignOrthogonality (P : Inputs.Frame G A) : Prop :=
  ∀ e : Budgets.Triple, (∫ p, F0 P p * phiU P e p ∂vol G) = 0

/-- The actual Bolza integral realization of KY's alternating cancellation. -/
def AlternatingCancellation (P : Inputs.Frame G A) (x y : Budgets.Triple) : Prop :=
  (∫ p, wMinus G x y p * diagMix P x p ∂vol G) = 0

/-- The mass entries of the KY correctors. -/
def CorrectorGram (P : Inputs.Frame G A) : Prop :=
  ∀ i j : Fin 3, (∫ p, Inputs.Z P i p * Inputs.Z P j p ∂vol G) =
    if i = j then Inputs.NZ P 0 else -(Inputs.NZ P 0) / 2

theorem finite_native (G : Geometry) : IsFiniteMeasure (vol G) :=
  LocalMaximalityModelSourceTrial.finite_volume (gC := G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection G.localDiffeo
      G.pullback)

theorem continuous_pair (M : Budgets.Mat) {a b : Space → Budgets.Triple}
    (ha : ∀ i, Continuous (fun p => a p i)) (hb : ∀ j, Continuous (fun p => b p j)) :
    Continuous (fun p => MassPointwise.pair M (a p) (b p)) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.mul (ha i)).mul (hb j)

theorem continuous_F (P : Inputs.Frame G A) : Continuous (Inputs.F P) :=
  continuous_finsetSum _ fun i _ => (P.smooth i).continuous.pow 2

theorem continuous_u (P : Inputs.Frame G A) (x : Budgets.Triple) (i : Fin 3) :
    Continuous (fun p => u P x p i) :=
  continuous_const.mul (Inputs.smooth_Z P i).continuous

theorem continuous_diagMix (P : Inputs.Frame G A) (x : Budgets.Triple) :
    Continuous (diagMix P x) := by
  have h : Continuous (fun p => ∑ i : Fin 3, P.phi i p * u P x p i) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (P.smooth i).continuous.mul (continuous_u P x i)
  exact continuous_const.mul h

theorem continuous_phiU (P : Inputs.Frame G A) (e : Budgets.Triple) :
    Continuous (phiU P e) :=
  continuous_pair _ (fun i => (P.smooth i).continuous) (fun i => (P.smooth i).continuous)

theorem continuous_offMix (P : Inputs.Frame G A) (x e : Budgets.Triple) :
    Continuous (offMix P x e) :=
  continuous_const.mul (continuous_pair _ (fun i => (P.smooth i).continuous)
    (continuous_u P x))

theorem continuous_uq (P : Inputs.Frame G A) (x e : Budgets.Triple) :
    Continuous (uq P x e) :=
  continuous_pair _ (continuous_u P x) (continuous_u P x)

theorem odd_integral (A : ThinPartAmbientL2.Cover G.group G.disjoint) (g : Space → ℝ)
    (hg : ∀ p, g (Antipodal.antipodal p) = -g p) : (∫ p, g p ∂vol G) = 0 := by
  have h := (MassIdentity.antipodal_preserving G A).integral_comp
    Antipodal.homeomorph.measurableEmbedding g
  change (∫ p, g (Antipodal.antipodal p) ∂vol G) = (∫ p, g p ∂vol G) at h
  rw [integral_congr_ae (ae_of_all _ hg), integral_neg] at h
  linarith only [h]

theorem u_even (P : Inputs.Frame G A) (x : Budgets.Triple) (p : Space) :
    u P x (Antipodal.antipodal p) = u P x p := by
  funext i
  simp only [u, Inputs.Z, P.odd, neg_sq]

theorem phi_odd (P : Inputs.Frame G A) (p : Space) :
    phi P (Antipodal.antipodal p) = -phi P p := funext fun i => P.odd p i

theorem diagMix_odd (P : Inputs.Frame G A) (x : Budgets.Triple) (p : Space) :
    diagMix P x (Antipodal.antipodal p) = -diagMix P x p := by
  simp [diagMix, Budgets.dot, phi_odd, u_even, Finset.sum_neg_distrib]

theorem offMix_odd (P : Inputs.Frame G A) (x e : Budgets.Triple) (p : Space) :
    offMix P x e (Antipodal.antipodal p) = -offMix P x e p := by
  simp [offMix, MassPointwise.pair, phi_odd, u_even, Finset.sum_neg_distrib]

theorem F0_even (P : Inputs.Frame G A) (p : Space) :
    F0 P (Antipodal.antipodal p) = F0 P p := by
  simp only [F0, Inputs.F, P.odd, neg_sq]

theorem phiU_even (P : Inputs.Frame G A) (e : Budgets.Triple) (p : Space) :
    phiU P e (Antipodal.antipodal p) = phiU P e p := by
  simp [phiU, Budgets.quad, phi_odd]

theorem uq_even (P : Inputs.Frame G A) (x e : Budgets.Triple) (p : Space) :
    uq P x e (Antipodal.antipodal p) = uq P x e p := by
  simp only [uq, u_even]

theorem shift_pair {w g : Space → ℝ} (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (s : ℝ) (hg : ∀ p, g p = s * g (Antipodal.antipodal p)) :
    (∫ p, w (Antipodal.antipodal p) * g p ∂vol G) =
      s * (∫ p, w p * g p ∂vol G) := by
  have h := (MassIdentity.antipodal_preserving G A).integral_comp
    Antipodal.homeomorph.measurableEmbedding (fun p => w p * g p)
  calc
    _ = ∫ p, s * (w (Antipodal.antipodal p) * g (Antipodal.antipodal p)) ∂vol G :=
      integral_congr_ae (ae_of_all _ fun p => calc
        _ = w (Antipodal.antipodal p) * (s * g (Antipodal.antipodal p)) :=
          congrArg (w (Antipodal.antipodal p) * ·) (hg p)
        _ = _ := by ring)
    _ = s * (∫ p, w (Antipodal.antipodal p) * g (Antipodal.antipodal p) ∂vol G) :=
      integral_const_mul s _
    _ = _ := congrArg (s * ·) h

end Bolza.KYBall.MassFields
