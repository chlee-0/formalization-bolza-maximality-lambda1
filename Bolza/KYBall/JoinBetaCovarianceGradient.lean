/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Inputs
import Bolza.GeneratorBeltramiAction
import Bolza.NativeChangeInner
import Bolza.NativeQuarterH1Change

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.JoinBetaCovarianceGradient

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Bundle
open scoped BigOperators ContDiff InnerProductSpace Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "Plane" => ThinPartFermi.Plane
local notation "M" => 𝓘(ℝ, Plane)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
private def nativeRaw (u : H) : Space → ℂ := by
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u)

local notation "ϕ" => fun (P : Inputs.Frame G A) i => Reference.lift G A (P.phi i) (P.smooth i)
local notation "dϕ" => fun (P : Inputs.Frame G A) i => Reference.gradient G (P.phi i)

theorem pullback_lift (P : Inputs.Frame G A) (ch : FormPullback.Change μ)
    (R : H →ₗ[ℝ] H)
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p))
    (i j : Fin 3) (a : ℝ) (hPhi : ∀ p, P.phi i (ch.map p) = a * P.phi j p) :
    R (ϕ P i) = a • (ϕ P j) := by
  letI := gR
  letI : CompactSpace Space := CurveTopology.compact_space
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
      G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle M 1 Plane (fun p : Space => TangentSpace M p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  apply T3NativeGeneratorAction.eq_smul_of_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A (R (ϕ P i)) (ϕ P j) a
  have hi := T3AxialBaseline.liftSmooth_ae G A (P.phi i) (P.smooth i)
  have hj := T3AxialBaseline.liftSmooth_ae G A (P.phi j) (P.smooth j)
  filter_upwards [hVal (ϕ P i), ch.preserving.quasiMeasurePreserving.ae_eq_comp hi, hj]
    with p h1 h2 h3
  change val (R (ϕ P i)) p = a * val (ϕ P j) p
  change val (ϕ P i) (ch.map p) = P.phi i (ch.map p) at h2
  rw [h1, h2, hPhi p, h3]

private theorem pair_eq_inner (P : Inputs.Frame G A) (i j : Fin 3) (p : Space) :
    Inputs.gradPair G (P.phi i) (P.phi j) p = 4 * inner ℝ (dϕ P i p) (dϕ P j p) := by
  simp only [Inputs.gradPair, Complex.inner, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- A signed pullback law of the smooth frame gives the polarized gradient law.
The same measure-preserving change transports both raw gradient factors. -/
theorem frame_pair_transport (P : Inputs.Frame G A) (ch : FormPullback.Change μ)
    (R : H →ₗ[ℝ] H) (D : H →ₗ[ℝ] (Space → ℂ))
    (hD : ∀ u, D u =ᵐ[μ] nativeRaw u)
    (hCov : ∀ u, D (R u) =ᵐ[μ] ch.covector (D u))
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p))
    (i j i' j' : Fin 3) (a b : ℝ)
    (hi : ∀ p, P.phi i (ch.map p) = a * P.phi i' p)
    (hj : ∀ p, P.phi j (ch.map p) = b * P.phi j' p) :
    ∀ᵐ p ∂μ, Inputs.gradPair G (P.phi i) (P.phi j) (ch.map p) =
      (a * b) * Inputs.gradPair G (P.phi i') (P.phi j') p := by
  have hRaw (k : Fin 3) : D (ϕ P k) =ᵐ[μ] dϕ P k :=
    (hD (ϕ P k)).trans (T3NativeH1Coefficient.smooth_raw_ae G A (P.phi k) (P.smooth k))
  have hR₁ := pullback_lift P ch R hVal i i' a hi
  have hR₂ := pullback_lift P ch R hVal j j' b hj
  have hInner := NativeChangeInner.covector_inner ch (D (ϕ P i)) (D (ϕ P j))
  filter_upwards [hInner, hCov (ϕ P i), hCov (ϕ P j), hRaw i', hRaw j',
    ch.preserving.quasiMeasurePreserving.ae_eq_comp (hRaw i),
    ch.preserving.quasiMeasurePreserving.ae_eq_comp (hRaw j)] with p hh hc₁ hc₂ hr₁ hr₂ hm₁ hm₂
  change D (ϕ P i) (ch.map p) = dϕ P i (ch.map p) at hm₁
  change D (ϕ P j) (ch.map p) = dϕ P j (ch.map p) at hm₂
  rw [pair_eq_inner, pair_eq_inner, ← hm₁, ← hm₂, ← hh, ← hc₁, ← hc₂, hR₁, hR₂]
  simp only [map_smul, Pi.smul_apply, hr₁, hr₂, real_inner_smul_left, real_inner_smul_right]
  ring

theorem gradient_cycle (P : Inputs.Frame G A) (i j : Fin 3) :
    ∀ᵐ p ∂μ, Inputs.gradPair G (P.phi i) (P.phi j) (GeneratorTransport.Generator.cycle.homeomorph p) =
      Inputs.gradPair G (P.phi (i + 2)) (P.phi (j + 2)) p := by
  obtain ⟨R, ch, hVal, _, _, hMap, _, hCov, _⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A .cycle
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hPhi (k : Fin 3) (p : Space) : P.phi k (ch.map p) = 1 * P.phi (k + 2) p := by
    rw [hMap, P.rotation]
    fin_cases k <;> norm_num [SphereGeneratorAction.matrix, Octahedral.cycle, Fin.sum_univ_three]
  filter_upwards [frame_pair_transport P ch R D hD (hCov D hD) hVal' i j (i + 2) (j + 2)
    1 1 (hPhi i) (hPhi j)] with p hp
  simpa only [hMap p, one_mul] using hp

theorem gradient_quarter (P : Inputs.Frame G A) :
    ∀ᵐ p ∂μ, Inputs.gradPair G (P.phi 0) (P.phi 0) (GlobalQuarter.homeomorph p) =
      Inputs.gradPair G (P.phi 1) (P.phi 1) p := by
  obtain ⟨R, ch, hMap, _, hVal, _, hCov⟩ := NativeQuarterH1Change.quarter_h1_change G A
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hPhi (p : Space) : P.phi 0 (ch.map p) = (-1) * P.phi 1 p := by
    rw [hMap]
    simpa [NativeQuarterCovariance.frameSign, NativeQuarterCovariance.framePerm] using P.quarter p 0
  filter_upwards [frame_pair_transport P ch R D hD (hCov D hD) hVal' 0 0 1 1
    (-1) (-1) hPhi hPhi] with p hp
  simpa only [hMap p, neg_mul, one_mul, neg_neg] using hp

end Bolza.KYBall.JoinBetaCovarianceGradient
