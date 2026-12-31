/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeQuarterBeltrami

/-! One native quarter-turn change for covectors and Beltrami coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeQuarterChange

open Bundle Complex GluedCurve CurveAtlas MeasureTheory
open GeneratorBeltramiAction NativeQuarterSource T3NativeQuarter
open scoped ComplexConjugate ContDiff Manifold UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "Q" => GlobalQuarter.homeomorph
local notation "Cv" => MeasurableFrame.canonicalCover

private theorem quarter_mdiff (p : Space) : MDifferentiableAt C C Q p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  let w := chart i k p
  have hw : w ∈ parameters k := by
    have h := (chart i k).map_source hp
    rwa [chart_target] at h
  obtain ⟨l, hl⟩ := chart_cover i k w hw
  have hq : Q p ∈ (chart i l).source := by
    have h := hl.2
    rwa [(chart i k).left_inv hp] at h
  have hd : HasDerivAt (ChartTransport.written (chart i k) (chart i l) Q)
      (deriv (coordinateMap i k l) w) w :=
    (((coordinate_analytic i k l).contDiffAt
      ((coordinateDomain_open i k l).mem_nhds hl)).differentiableAt (by simp)).hasDerivAt
  exact ChartTransport.mdiff_of_written (chart i k) (chart i l) (chart_mem i k) (chart_mem i l)
    Q p hp hq GlobalQuarter.homeomorph.continuous.continuousAt _ hd

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "μN" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw Cv G.rho
local notation "NU" => GeneratorTransport.sourceSelected Cv G.rho

set_option backward.isDefEq.respectTransparency false in
/-- The actual quarter turn gives one measure-preserving change. Its phase
simultaneously transports every raw tangent field and the selected basis. -/
theorem quarter_change :
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
    ∃ ch : FormPullback.Change μN,
      (∀ p, ch.map p = Q p) ∧ ch.anti = false ∧
      (∀ V : Space → ThinPartFermi.Plane,
        RAW (LocalMaximalitySourceIsometryH1.tfield Q V) = ch.covector (RAW V)) ∧
      (∀ n : Fin 3, ch.beltrami (NU n) = (sourceSign n : ℂ) • NU (sourceIndex n)) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  choose c hc hCov hMu using fun p => NativeQuarterBeltrami.cell_beltrami_at G Cv p
  let ch : FormPullback.Change μN :=
    { map := GlobalQuarter.homeomorph.toMeasurableEquiv
      preserving := quarter_measurePreserving G
      phase := c
      unit := Filter.Eventually.of_forall hc
      anti := false }
  refine ⟨ch, fun p => rfl, rfl, ?_, ?_⟩
  · intro V
    funext p
    let W := LocalMaximalitySourceIsometryH1.tfield Q V
    change LocalMaximalityCurveCoefficient.coefficient Cv G.rho
        (fun q => LocalMaximalityModelMetric.tangentEquiv q (W q)) p =
      LocalMaximalityCurveCoefficient.coefficient Cv G.rho
        (fun q => LocalMaximalityModelMetric.tangentEquiv q (V q)) (Q p) * c p
    apply hCov p
    have hP : MDifferentiableAt P P Q p := (realQuarter G).contMDiff.mdifferentiable (by simp) p
    have hPs : MDifferentiableAt P P GlobalQuarter.homeomorph.symm (Q p) :=
      (realQuarter G).symm.contMDiff.mdifferentiable (by simp) (Q p)
    have hchain := mfderiv_comp_apply_of_eq (Q p) hP hPs
      (GlobalQuarter.homeomorph.symm_apply_apply p) (V (Q p))
    have hid : (Q ∘ GlobalQuarter.homeomorph.symm : Space → Space) = id :=
      funext GlobalQuarter.homeomorph.apply_symm_apply
    rw [hid, mfderiv_id] at hchain
    rw [← GeneratorDensityInvariant.bridge Q p (quarter_mdiff p) hP (W p)]
    congr 1
    exact hchain.symm
  · intro n
    funext p
    change NU n (Q p) * conj (c p) ^ 2 = (sourceSign n : ℂ) * NU (sourceIndex n) p
    exact hMu p n

end Bolza.NativeQuarterChange

#print axioms Bolza.NativeQuarterChange.quarter_change
