/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinCorrectorTransport
import Bolza.KYBall.AreaResponseVarianceRotations
import Bolza.NativeQuarterH1Change
import Bolza.CharacterPremiseLaws

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.IntegralMixedTransport

open GluedCurve MeasureTheory WPNativeBolzaEvaluation
open GeneratorTransport (Generator)
open scoped BigOperators Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- The four rotations used in the signed permutation calculations. -/
inductive Rotation
  | halfX | halfZ | cycle | quarter

def Rotation.perm : Rotation → Fin 3 → Fin 3
  | .halfX | .halfZ => id
  | .cycle => fun i => i + 2
  | .quarter => ![1, 0, 2]

def Rotation.sign : Rotation → Fin 3 → ℝ
  | .halfX => ![1, -1, -1]
  | .halfZ => ![-1, -1, 1]
  | .cycle => fun _ => 1
  | .quarter => ![-1, 1, 1]

/-- The sign of the coordinate permutation, which acts on the differences of squares. -/
def Rotation.det : Rotation → ℝ
  | .quarter => -1
  | _ => 1

def Rotation.directionSign (g : Rotation) (i : Fin 3) : ℝ := g.det * g.sign i

def Rotation.homeomorph : Rotation → (Space ≃ₜ Space)
  | .halfX => Generator.reciprocal.homeomorph
  | .halfZ => Generator.negation.homeomorph
  | .cycle => Generator.cycle.homeomorph
  | .quarter => GlobalQuarter.homeomorph

theorem phi_law (P : Inputs.Frame G A) (g : Rotation) (p : Space) (i : Fin 3) :
    P.phi i (g.homeomorph p) = g.sign i * P.phi (g.perm i) p := by
  cases g
  · rw [Rotation.homeomorph, P.rotation]
    fin_cases i <;> norm_num [Rotation.perm, Rotation.sign, SphereGeneratorAction.matrix,
      Octahedral.turnX, Fin.sum_univ_three]
  · rw [Rotation.homeomorph, P.rotation]
    fin_cases i <;> norm_num [Rotation.perm, Rotation.sign, SphereGeneratorAction.matrix,
      Octahedral.turnZ, Fin.sum_univ_three]
  · rw [Rotation.homeomorph, P.rotation]
    fin_cases i <;> norm_num [Rotation.perm, Rotation.sign, SphereGeneratorAction.matrix,
      Octahedral.cycle, Fin.sum_univ_three]
  · rw [Rotation.homeomorph, P.quarter]
    fin_cases i <;> norm_num [Rotation.perm, Rotation.sign, NativeQuarterCovariance.frameSign,
      NativeQuarterCovariance.framePerm]

theorem z_law (P : Inputs.Frame G A) (g : Rotation) (p : Space) (i : Fin 3) :
    Inputs.Z P i (g.homeomorph p) = g.det * Inputs.Z P (g.perm i) p := by
  simp only [Inputs.Z, phi_law]
  cases g <;> fin_cases i <;>
    norm_num [Rotation.perm, Rotation.sign, Rotation.det] <;> ring

theorem axis_scaled (G : Geometry) (i : Fin 3) :
    Inputs.mu G i = (HarmonicBasis.scale G * T3Corrector.dt i) •
      GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho i := by
  funext p
  simpa only [HarmonicBasis.scale, Pi.smul_apply] using
    AreaResponseVarianceRotations.axis_normalization G i p

private theorem axis_transport (g : Rotation) (ch : FormPullback.Change μ)
    (s : Fin 3 → ℝ) (hs : ∀ i, T3Corrector.dt i * s i = g.directionSign i * T3Corrector.dt (g.perm i))
    (h : ∀ i, ch.beltrami (NU i) = (s i : ℂ) • NU (g.perm i)) (i : Fin 3) :
    ch.beltrami (Inputs.mu G i) =ᵐ[μ] g.directionSign i • Inputs.mu G (g.perm i) := by
  rw [axis_scaled G i, axis_scaled G (g.perm i),
    ← CharacterPremiseLaws.smul_ofReal (HarmonicBasis.scale G * T3Corrector.dt i) (NU i),
    ChangeComp.beltrami_smul, h, CharacterPremiseLaws.smul_ofReal, CharacterPremiseLaws.smul_ofReal,
    smul_smul, smul_smul]
  rw [mul_assoc, hs, mul_left_comm (HarmonicBasis.scale G)]

private theorem smooth_transport (ch : FormPullback.Change μ) (R : H →ₗ[ℝ] H)
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p))
    (D : H →ₗ[ℝ] (Space → ℂ))
    (hD : ∀ f hf, D (Reference.lift G A f hf) =ᵐ[μ] Reference.gradient G f)
    (hCov : ∀ u, D (R u) =ᵐ[μ] ch.covector (D u))
    (f f' : Space → ℝ) (hf : Reference.Smooth f) (hf' : Reference.Smooth f') (s : ℝ)
    (h : ∀ p, f (ch.map p) = s * f' p) :
    ch.covector (Reference.gradient G f) =ᵐ[μ] s • Reference.gradient G f' := by
  let u := Reference.lift G A f hf
  let v := Reference.lift G A f' hf'
  have hR : R u = s • v := JoinCorrectorTransport.lift_pullback ch R hVal f f' hf hf' s h
  have hC := hCov u
  rw [hR, map_smul] at hC
  refine (ChangeComp.covector_congr_ae ch _ _ (hD f hf).symm).trans (hC.symm.trans ?_)
  filter_upwards [hD f' hf'] with p hp
  exact congrArg (fun z : ℂ => s • z) hp

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
private def nativeRaw (u : H) : Space → ℂ := by
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u)

private theorem rotation_covectors (P : Inputs.Frame G A) (g : Rotation)
    (ch : FormPullback.Change μ) (R : H →ₗ[ℝ] H)
    (hMap : ∀ p, ch.map p = g.homeomorph p)
    (hVal : ∀ u, (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (g.homeomorph p))
    (hCov : ∀ (D : H →ₗ[ℝ] (Space → ℂ)), (∀ u, D u =ᵐ[μ] nativeRaw u) →
      ∀ u, D (R u) =ᵐ[μ] ch.covector (D u)) :
    (∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] g.sign i • EnergyFrame.X P (g.perm i)) ∧
    (∀ i, ch.covector (Reference.gradient G (Inputs.Z P i)) =ᵐ[μ]
      g.det • Reference.gradient G (Inputs.Z P (g.perm i))) := by
  obtain ⟨_, _, _, D, _, hD⟩ := T3NativeH1Coefficient.quotient_admission G A
  have hVal' (u : H) : (val (R u) : Space → ℝ) =ᵐ[μ] fun p => val u (ch.map p) := by
    filter_upwards [hVal u] with p hp
    simpa only [hMap p] using hp
  have hS (f : Space → ℝ) (hf : Reference.Smooth f) :
      D (Reference.lift G A f hf) =ᵐ[μ] Reference.gradient G f :=
    (hD (Reference.lift G A f hf)).trans (T3NativeH1Coefficient.smooth_raw_ae G A f hf)
  exact ⟨fun i => smooth_transport ch R hVal' D hS (hCov D hD)
      (P.phi i) (P.phi (g.perm i)) (P.smooth i) (P.smooth (g.perm i)) (g.sign i)
      (fun p => (congrArg (P.phi i) (hMap p)).trans (phi_law P g p i)),
    fun i => smooth_transport ch R hVal' D hS (hCov D hD)
      (Inputs.Z P i) (Inputs.Z P (g.perm i)) (Inputs.smooth_Z P i) (Inputs.smooth_Z P (g.perm i)) g.det
      (fun p => (congrArg (Inputs.Z P i) (hMap p)).trans (z_law P g p i))⟩

/-- The same native measure-preserving change transports both gradient factors
and harmonic coefficients in the KY coordinate order. -/
theorem rotation_law (P : Inputs.Frame G A) (g : Rotation) :
    ∃ ch : FormPullback.Change μ,
      (∀ p, ch.map p = g.homeomorph p) ∧ ch.anti = false ∧
      (∀ i, ch.beltrami (Inputs.mu G i) =ᵐ[μ] g.directionSign i • Inputs.mu G (g.perm i)) ∧
      (∀ i, ch.covector (EnergyFrame.X P i) =ᵐ[μ] g.sign i • EnergyFrame.X P (g.perm i)) ∧
      (∀ i, ch.covector (Reference.gradient G (Inputs.Z P i)) =ᵐ[μ]
        g.det • Reference.gradient G (Inputs.Z P (g.perm i))) := by
  cases g with
  | halfX =>
    obtain ⟨R, ch, hVal, _, _, hMap, hAnti, hCov, h⟩ :=
      GeneratorBeltramiAction.generator_beltrami_change G A .reciprocal
    exact ⟨ch, hMap, hAnti, axis_transport .halfX ch Generator.reciprocal.sign (fun i => by fin_cases i <;>
      norm_num [Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
        Generator.sign, Octahedral.charX, T3Corrector.dt]) h,
      rotation_covectors P .halfX ch R hMap hVal hCov⟩
  | halfZ =>
    obtain ⟨R, ch, hVal, _, _, hMap, hAnti, hCov, h⟩ :=
      GeneratorBeltramiAction.generator_beltrami_change G A .negation
    exact ⟨ch, hMap, hAnti, axis_transport .halfZ ch Generator.negation.sign (fun i => by fin_cases i <;>
      norm_num [Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
        Generator.sign, Octahedral.charZ, T3Corrector.dt]) h,
      rotation_covectors P .halfZ ch R hMap hVal hCov⟩
  | cycle =>
    obtain ⟨R, ch, hVal, _, _, hMap, hAnti, hCov, h⟩ :=
      GeneratorBeltramiAction.generator_beltrami_change G A .cycle
    refine ⟨ch, hMap, hAnti, axis_transport .cycle ch Generator.cycle.sign ?_ ?_,
      rotation_covectors P .cycle ch R hMap hVal hCov⟩
    · intro i
      fin_cases i <;> norm_num [Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
        Generator.sign, T3Corrector.dt]
    · intro i
      have hi : Generator.cycle.index i = Rotation.cycle.perm i := by fin_cases i <;> rfl
      simpa only [hi] using h i
  | quarter =>
    obtain ⟨R, ch, hMap, hAnti, hVal, h, hCov⟩ := NativeQuarterH1Change.quarter_h1_change G A
    exact ⟨ch, hMap, hAnti, axis_transport .quarter ch NativeQuarterSource.sourceSign (fun i => by fin_cases i <;>
      norm_num [Rotation.perm, Rotation.directionSign, Rotation.det, Rotation.sign,
        NativeQuarterSource.sourceSign, T3Corrector.dt]) h,
      rotation_covectors P .quarter ch R hMap hVal hCov⟩

end Bolza.KYBall.IntegralMixedTransport
