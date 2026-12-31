/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPCover
public import Bolza.GeneratorTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPGenerators
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas GeneratorTransport WPNativeBolzaEvaluation
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

theorem domain_open (g : Generator) (i j : Bool) (k l : Kind) :
    IsOpen (g.domain i j k l) := by
  cases g
  · exact GlobalReciprocal.coordinateDomain_open i k l
  · exact GlobalNegation.coordinateDomain_open i k l
  · exact CycleSource.coordinateDomain_open i j k l

theorem coordinate_analytic (g : Generator) (i j : Bool) (k l : Kind) :
    ContDiffOn ℂ ω (g.coordinate i j k l) (g.domain i j k l) := by
  cases g
  · exact GlobalReciprocal.coordinate_analytic i k l
  · exact GlobalNegation.coordinate_analytic i k l
  · exact CycleSource.coordinate_analytic i j k l

theorem target_source (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) :
    g.homeomorph ((chart i k).symm w) ∈ (chart (g.targetSide i j) l).source := by
  cases g
  · exact hw.2
  · exact hw.2
  · exact hw.2.2

/-- The already constructed generators are analytic at every actual point,
including ramified centers. Only their genuine coordinate domains are used. -/
theorem contMDiff (g : Generator) : ContMDiff CC CC ω g.homeomorph := by
  intro p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  have hw : chart i k p ∈ parameters k := by
    have h := (chart i k).map_source hp
    rwa [chart_target] at h
  obtain ⟨j,l,hd⟩ := g.cover i k (chart i k p) hw
  have ht : g.homeomorph p ∈ (chart (g.targetSide i j) l).source := by
    simpa only [(chart i k).left_inv hp] using target_source g i j k l _ hd
  apply WPNativeComplexCover.manifold_of_expression g.homeomorph
    (chart i k) (chart_mem i k) (chart (g.targetSide i j) l)
    (chart_mem (g.targetSide i j) l) p hp ht g.homeomorph.continuous.continuousAt
  have ha := ((coordinate_analytic g i j k l) _ hd).contDiffAt
    ((domain_open g i j k l).mem_nhds hd)
  cases g <;> exact ha

/-- The literal inverse is the third iterate for reciprocal/negation and the
second iterate for cycle, as in the existing global homeomorphisms. -/
theorem symm_contMDiff (g : Generator) : ContMDiff CC CC ω g.homeomorph.symm := by
  cases g
  · exact (contMDiff .reciprocal).comp
      ((contMDiff .reciprocal).comp (contMDiff .reciprocal))
  · exact (contMDiff .negation).comp
      ((contMDiff .negation).comp (contMDiff .negation))
  · exact (contMDiff .cycle).comp (contMDiff .cycle)

def complexDiffeomorph (g : Generator) : Diffeomorph CC CC Space Space ω where
  toEquiv := g.homeomorph.toEquiv
  contMDiff_toFun := contMDiff g
  contMDiff_invFun := symm_contMDiff g

theorem complexDiffeomorph_apply (g : Generator) (p : Space) :
    complexDiffeomorph g p=g.homeomorph p := rfl

/-- Actual SAME-G metric symmetry is derived, not supplied as a generator law. -/
theorem metric (G : Geometry) (g : Generator) (p : Space)
    (v w : TangentSpace P p) :
    letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
    inner ℝ (mfderiv P P g.homeomorph p v) (mfderiv P P g.homeomorph p w)=
      inner ℝ v w := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  exact T3NativeWPCover.metric G (complexDiffeomorph g) p v w

/-- Native atlas volume stays distinct from numerical chamber/source measures. -/
theorem native_measurePreserving (G : Geometry) (g : Generator) :
    MeasurePreserving g.homeomorph
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) :=
  T3NativeWPCover.native_measurePreserving G (complexDiffeomorph g)

end Bolza.T3NativeWPGenerators

run_cmd do
  for n in [
    ``Bolza.T3NativeWPGenerators.domain_open,
    ``Bolza.T3NativeWPGenerators.coordinate_analytic,
    ``Bolza.T3NativeWPGenerators.target_source,
    ``Bolza.T3NativeWPGenerators.contMDiff,
    ``Bolza.T3NativeWPGenerators.symm_contMDiff,
    ``Bolza.T3NativeWPGenerators.complexDiffeomorph,
    ``Bolza.T3NativeWPGenerators.complexDiffeomorph_apply,
    ``Bolza.T3NativeWPGenerators.metric,
    ``Bolza.T3NativeWPGenerators.native_measurePreserving] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.domain_open
#print axioms Bolza.T3NativeWPGenerators.domain_open
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.coordinate_analytic
#print axioms Bolza.T3NativeWPGenerators.coordinate_analytic
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.target_source
#print axioms Bolza.T3NativeWPGenerators.target_source
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.contMDiff
#print axioms Bolza.T3NativeWPGenerators.contMDiff
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.symm_contMDiff
#print axioms Bolza.T3NativeWPGenerators.symm_contMDiff
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.complexDiffeomorph
#print axioms Bolza.T3NativeWPGenerators.complexDiffeomorph
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.complexDiffeomorph_apply
#print axioms Bolza.T3NativeWPGenerators.complexDiffeomorph_apply
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.metric
#print axioms Bolza.T3NativeWPGenerators.metric
set_option pp.proofs true in
#print Bolza.T3NativeWPGenerators.native_measurePreserving
#print axioms Bolza.T3NativeWPGenerators.native_measurePreserving
