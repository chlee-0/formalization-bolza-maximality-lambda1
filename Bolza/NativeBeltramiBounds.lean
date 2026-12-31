/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GeneratorTransport
public import Bolza.T3NativeWPGram
public import Bolza.LocalMaximalityModelSourceTrial

/-! Measurability and L∞ bounds of the actual Beltrami bases (premises `hm1/hb1/hm2/hb2` of
`CharacterIdentityAe.character_premise_ae`).

* `ae_bound_of_memLp_top`: an essentially bounded function has an a.e. real bound.
* `nu_bounds`: on the SAME native volume, `NU n = sourceSelected canonicalCover G.rho n`
  (V₁) and `I • NU n` (V₂) are a.e. strongly measurable and a.e. bounded. Source:
  `GeneratorTransport.sourceSelected_memLp` at q = ⊤ with `G.compatible`, `G.positive` and the
  derived `T3NativeWPGram.rho_continuous`.

No change, frame law, splitting identity, family, WP coverage or radius follows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.NativeBeltramiBounds
open Complex Set Topology MeasureTheory Bundle
open GluedCurve CurveAtlas
open scoped ENNReal Manifold ContDiff

/-- An essentially bounded function has an a.e. real bound. -/
theorem ae_bound_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f ⊤ μ) : ∃ c : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ c := by
  have hne : eLpNormEssSup f μ ≠ ⊤ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    exact h.ne
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  calc ‖f x‖ = (‖f x‖ₑ).toReal := (toReal_enorm _).symm
    _ ≤ (eLpNormEssSup f μ).toReal := ENNReal.toReal_mono hne hx

local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "NU" => GeneratorTransport.sourceSelected MeasurableFrame.canonicalCover G.rho

/-- Both real Beltrami bases are a.e. strongly measurable and a.e. bounded. -/
theorem nu_bounds (n : Fin 3) :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
      G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
    AEStronglyMeasurable (NU n) mu0 ∧ (∃ c : ℝ, ∀ᵐ p ∂mu0, ‖NU n p‖ ≤ c) ∧
      AEStronglyMeasurable (I • NU n) mu0 ∧ ∃ c : ℝ, ∀ᵐ p ∂mu0, ‖(I • NU n) p‖ ≤ c := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsFiniteMeasure mu0 := LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo HG
  have h := GeneratorTransport.sourceSelected_memLp MeasurableFrame.canonicalCover G.rho
    G.compatible (T3NativeWPGram.rho_continuous G) G.positive mu0 n ⊤
  have h2 := h.const_smul I
  exact ⟨h.aestronglyMeasurable, ae_bound_of_memLp_top h, h2.aestronglyMeasurable,
    ae_bound_of_memLp_top h2⟩

end Bolza.NativeBeltramiBounds

#print axioms Bolza.NativeBeltramiBounds.ae_bound_of_memLp_top
#print axioms Bolza.NativeBeltramiBounds.nu_bounds
