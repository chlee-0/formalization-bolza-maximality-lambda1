/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorBeltramiAction

/-! The second real basis `I • ν n` of the Beltrami directions.

`v ↦ μ_v = conj(q_v)/ρ` is conjugate linear, so V₁ is the real span of `ν n` and V₂ the
real span of `I • ν n` (not pointwise real/imaginary parts).
* `beltrami_smul`: `ch.beltrami (c • μ) = twist ch.anti c • ch.beltrami μ`.
* `beltrami_imag_holo`: for `anti = false` the real sign law passes to `I • μ` unchanged.
* `beltrami_imag_anti`: for `anti = true` the sign is reversed on `I • μ`, as needed for
  the antipodal parity (V₁ odd, V₂ even).
* `generator_real_bases`: for each actual generator, `GeneratorBeltramiAction`'s Change and
  H1 action act on BOTH real bases by `k.sign`/`k.index`.

No antipodal `Change`, splitting identity, family, WP coverage or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.GeneratorBeltramiImag
open Complex Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas GeneratorTransport

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

section Generic
variable {X : Type*} [MeasurableSpace X] {vol : Measure X}

/-- `Change.beltrami` is complex linear for `anti = false` and conjugate linear for
`anti = true`. -/
theorem beltrami_smul (g : FormPullback.Change vol) (c : ℂ) (mu : X → ℂ) :
    g.beltrami (c • mu) = FormPullback.twist g.anti c • g.beltrami mu := by
  funext x
  simp only [FormPullback.Change.beltrami, Pi.smul_apply, smul_eq_mul]
  cases g.anti <;> simp [FormPullback.twist, map_mul] <;> ring

/-- A holomorphic change keeps the real sign on the second real basis `I • mu`. -/
theorem beltrami_imag_holo (g : FormPullback.Change vol) (hanti : g.anti = false)
    (mu nu : X → ℂ) (s : ℝ) (h : g.beltrami mu = (s : ℂ) • nu) :
    g.beltrami (I • mu) = (s : ℂ) • (I • nu) := by
  rw [beltrami_smul, h, hanti]
  funext x
  simp only [FormPullback.twist, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, if_false]
  ring

/-- An antiholomorphic change reverses the real sign on `I • mu`. -/
theorem beltrami_imag_anti (g : FormPullback.Change vol) (hanti : g.anti = true)
    (mu nu : X → ℂ) (s : ℝ) (h : g.beltrami mu = (s : ℂ) • nu) :
    g.beltrami (I • mu) = ((-s : ℝ) : ℂ) • (I • nu) := by
  rw [beltrami_smul, h, hanti]
  funext x
  simp only [FormPullback.twist, Pi.smul_apply, smul_eq_mul, if_true, conj_I, ofReal_neg]
  ring

end Generic

section Native
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
variable (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "sv" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D0n" => LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "M0n" => LocalMaximalitySourceRayleigh.massForm G.group G.disjoint
  G.projection G.quotient G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
local notation "NU" => sourceSelected MeasurableFrame.canonicalCover G.rho

/-- Both real bases `NU n` (V₁) and `I • NU n` (V₂) of the actual selected source basis
carry the same generator law, on the SAME `Change` and H1 action. -/
theorem generator_real_bases (k : Generator) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ∃ (R : H0 →ₗ[ℝ] H0) (ch : FormPullback.Change mu0),
      (∀ u v, D0n (R u) (R v) = D0n u v) ∧ (∀ u v, M0n (R u) (R v) = M0n u v) ∧
      (∀ x, ch.map x = k.homeomorph x) ∧ ch.anti = false ∧
      (∀ D : H0 →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[mu0] RAW (GRAD u)) →
        ∀ u, D (R u) =ᵐ[mu0] ch.covector (D u)) ∧
      (∀ n : Fin 3, ch.beltrami (NU n) = (k.sign n : ℂ) • NU (k.index n)) ∧
      ∀ n : Fin 3, ch.beltrami (I • NU n) = (k.sign n : ℂ) • (I • NU (k.index n)) := by
  obtain ⟨R, ch, -, hD0, hM0, hmap, hanti, hlaw, hB⟩ :=
    GeneratorBeltramiAction.generator_beltrami_change G A k
  exact ⟨R, ch, hD0, hM0, hmap, hanti, hlaw, hB,
    fun n => beltrami_imag_holo ch hanti _ _ (k.sign n) (hB n)⟩

end Native
end Bolza.GeneratorBeltramiImag

#print axioms Bolza.GeneratorBeltramiImag.beltrami_smul
#print axioms Bolza.GeneratorBeltramiImag.beltrami_imag_holo
#print axioms Bolza.GeneratorBeltramiImag.beltrami_imag_anti
#print axioms Bolza.GeneratorBeltramiImag.generator_real_bases
