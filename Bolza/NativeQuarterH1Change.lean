/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeQuarterChange
public import Bolza.ChangeComp

/-! The quarter-turn change acts on the selected gradients of the native H1 pullback. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeQuarterH1Change

open Bundle GluedCurve MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "Q" => GlobalQuarter.homeomorph
local notation "Cv" => MeasurableFrame.canonicalCover

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "vol" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection
  G.quotient G.projection_eq G.localDiffeo HG A
local notation "value" => ThinPartSourceH1.value G.group G.disjoint G.projection
  G.quotient G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection
  G.quotient G.projection_eq G.localDiffeo HG A
local notation "raw" => LocalMaximalityCurveH1Coefficient.raw Cv G.rho
local notation "selected" => GeneratorTransport.sourceSelected Cv G.rho

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native H1 pullback and the selected Beltrami basis use the same quarter change. -/
theorem quarter_h1_change :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
          G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∃ (R : H →ₗ[ℝ] H) (ch : FormPullback.Change vol),
      (∀ p, ch.map p = Q p) ∧ ch.anti = false ∧
      (∀ u, ((value (R u) : Lp ℝ 2 vol) : Space → ℝ) =ᵐ[vol]
        fun p => (value u : Space → ℝ) (Q p)) ∧
      (∀ n : Fin 3, ch.beltrami (selected n) =
        (NativeQuarterSource.sourceSign n : ℂ) • selected (NativeQuarterSource.sourceIndex n)) ∧
      (∀ D : H →ₗ[ℝ] (Space → ℂ), (∀ u, D u =ᵐ[vol] raw (grad u)) →
        ∀ u, D (R u) =ᵐ[vol] ch.covector (D u)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
        G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hQ : ContMDiff P P ∞ (GlobalQuarter.homeomorph : Space → Space) :=
    (T3NativeQuarter.realQuarter G).contMDiff.of_le le_top
  have hQi : ContMDiff P P ∞ (GlobalQuarter.homeomorph.symm : Space → Space) :=
    (T3NativeQuarter.realQuarter G).symm.contMDiff.of_le le_top
  have hIsometry : ∀ p (v w : TangentSpace P p),
      @inner ℝ (TangentSpace P (Q p)) _
        (mfderiv P P Q p v) (mfderiv P P Q p w) =
        @inner ℝ (TangentSpace P p) _ v w :=
    T3NativeQuarter.metric G
  have hVolume := T3NativeQuarter.quarter_measurePreserving G
  let R := LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A Q hQ hQi hVolume hIsometry
  obtain ⟨ch, hMap, hAnti, hRaw, hBeltrami⟩ := NativeQuarterChange.quarter_change G
  refine ⟨R, ch, hMap, hAnti, ?_, hBeltrami, ?_⟩
  · intro u
    change ((value (LocalMaximalitySourceIsometryH1.action G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A Q hQ hQi hVolume hIsometry u) :
        Lp ℝ 2 vol) : Space → ℝ) =ᵐ[vol] _
    rw [LocalMaximalitySourceIsometryH1.action_value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A Q hQ hQi hVolume hIsometry u]
    exact Lp.coeFn_compMeasurePreserving (value u) hVolume
  · intro D hD u
    have hGradient := LocalMaximalitySourceIsometryH1.action_gradient G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A Q hQ hQi
      hVolume hIsometry u
    have hRawTransport := LocalMaximalityCurveH1Coefficient.raw_congr_ae Cv G.rho vol _ _ hGradient
    rw [hRaw (grad u)] at hRawTransport
    exact (hD (R u)).trans (hRawTransport.trans (ChangeComp.covector_congr_ae ch _ _ (hD u).symm))

end Bolza.NativeQuarterH1Change

#print axioms Bolza.NativeQuarterH1Change.quarter_h1_change
