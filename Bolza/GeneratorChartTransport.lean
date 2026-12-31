/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ChartTransport
public import Bolza.GeneratorTransport
public import Bolza.LocalMaximalityCurveCoefficient

/-! Chart transport for the actual generators (covector law, chart-pair step).

For an actual generator g (`GeneratorTransport.Generator`: reciprocal, negation, cycle) and
a chart pair with `w ∈ g.domain i j k l`, the transition of `g.homeomorph` from the
`CurveAtlas` chart (i,k) to (g.targetSide i j, l) is literally `g.coordinate i j k l`
(`written_eq`), analytic on the open domain. With `ChartTransport`:

* `generator_mdiff`: g is differentiable at `p = (chart i k).symm w` for `𝓘(ℝ,ℂ)`.
* `generator_transport`: `d(chart')_{g p} (dg_p v) = deriv (g.coordinate) w · d(chart)_p v`.
* `coefficient_law`: with positive densities and `Generator.DensityInvariant rho`,
  `localCoefficient rho i k p v = localCoefficient rho i' l (g p) (dg_p v) · pullPhase d`,
  `d = deriv (g.coordinate i j k l) w`, and `‖pullPhase d‖ = 1`.

This is the covector law in ONE chart pair. Not in this file: the change from these charts to the
`MeasurableFrame.Cover` cell charts of p and g p (`FrameChange` phases), the P/Ic bridge
`tangentEquiv` used by `raw`, and the a.e. assembly of a `FormPullback.Change`. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Bolza.GeneratorChartTransport
open Complex Topology Filter
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas GeneratorTransport ChartTransport

local notation "Ic" => 𝓘(ℝ, ℂ)

theorem domain_open (g : Generator) (i j : Bool) (k l : Kind) : IsOpen (g.domain i j k l) := by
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

theorem deriv_ne_zero (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) : deriv (g.coordinate i j k l) w ≠ 0 := by
  cases g
  · exact reciprocal_derivative_ne_zero i k l w hw
  · exact negation_derivative_ne_zero i k l w hw
  · exact cycle_derivative_ne_zero i j k l w hw

/-- The chart transition of the actual generator is its literal coordinate map. -/
theorem written_eq (g : Generator) (i j : Bool) (k l : Kind) :
    written (chart i k) (chart (g.targetSide i j) l) g.homeomorph = g.coordinate i j k l := by
  cases g <;> rfl

theorem target_mem (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) : w ∈ (chart i k).target := by
  cases g
  · exact hw.1
  · exact hw.1
  · exact hw.1

theorem image_mem (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) :
    g.homeomorph ((chart i k).symm w) ∈ (chart (g.targetSide i j) l).source := by
  cases g
  · exact hw.2
  · exact hw.2
  · exact hw.2.2

theorem has_deriv (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) :
    HasDerivAt (written (chart i k) (chart (g.targetSide i j) l) g.homeomorph)
      (deriv (g.coordinate i j k l) w) ((chart i k) ((chart i k).symm w)) := by
  rw [written_eq, (chart i k).right_inv (target_mem g i j k l w hw)]
  exact (((coordinate_analytic g i j k l).contDiffAt
    ((domain_open g i j k l).mem_nhds hw)).differentiableAt (by simp)).hasDerivAt

theorem generator_mdiff (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) :
    MDifferentiableAt Ic Ic g.homeomorph ((chart i k).symm w) :=
  mdiff_of_written (chart i k) (chart (g.targetSide i j) l) (chart_mem i k)
    (chart_mem (g.targetSide i j) l) g.homeomorph ((chart i k).symm w)
    ((chart i k).map_target (target_mem g i j k l w hw)) (image_mem g i j k l w hw)
    g.homeomorph.continuous.continuousAt _ (has_deriv g i j k l w hw)

/-- Tangent coordinates in the two charts are related by the complex derivative. -/
theorem generator_transport (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) (v : TangentSpace Ic ((chart i k).symm w)) :
    toC (mfderiv Ic Ic (chart (g.targetSide i j) l) (g.homeomorph ((chart i k).symm w))
      (mfderiv Ic Ic g.homeomorph ((chart i k).symm w) v)) =
      deriv (g.coordinate i j k l) w * toC (mfderiv Ic Ic (chart i k) ((chart i k).symm w) v) :=
  chart_transport (chart i k) (chart (g.targetSide i j) l) (chart_mem i k)
    (chart_mem (g.targetSide i j) l) g.homeomorph ((chart i k).symm w)
    ((chart i k).map_target (target_mem g i j k l w hw)) (image_mem g i j k l w hw)
    (generator_mdiff g i j k l w hw) _ (has_deriv g i j k l w hw) v

theorem coordinates_eq (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v : TangentSpace Ic p) :
    LocalConformalFrame.coordinates i k p hp v = toC (mfderiv Ic Ic (chart i k) p v) := rfl

/-- The local covector law in ONE chart pair: the normalized conjugate coefficient of v at p
is that of `dg_p v` at `g p` times the unit phase `pullPhase d`. -/
theorem coefficient_law (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ i k p, 0 < rho i k p) (g : Generator) (hinv : g.DensityInvariant rho)
    (i j : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ g.domain i j k l)
    (v : TangentSpace Ic ((chart i k).symm w)) :
    LocalMaximalityCurveCoefficient.localCoefficient rho i k ((chart i k).symm w)
        ((chart i k).map_target (target_mem g i j k l w hw)) v =
      LocalMaximalityCurveCoefficient.localCoefficient rho (g.targetSide i j) l
          (g.homeomorph ((chart i k).symm w)) (image_mem g i j k l w hw)
          (mfderiv Ic Ic g.homeomorph ((chart i k).symm w) v) *
        pullPhase (deriv (g.coordinate i j k l) w) := by
  set d := deriv (g.coordinate i j k l) w with hdd
  have hd : d ≠ 0 := deriv_ne_zero g i j k l w hw
  have hr := hinv i j k l w hw
  have hsrc : rho i k (QuadraticGram.parameterPoint i k w (g.source_target i j k l w hw).1) =
      rho i k ⟨(chart i k).symm w, (chart i k).map_target (target_mem g i j k l w hw)⟩ :=
    congrArg (rho i k) (Subtype.ext rfl)
  have htgt : rho (g.targetSide i j) l
        (QuadraticGram.parameterPoint _ l (g.coordinate i j k l w) (g.source_target i j k l w hw).2.1) =
      rho (g.targetSide i j) l ⟨g.homeomorph ((chart i k).symm w), image_mem g i j k l w hw⟩ :=
    congrArg (rho (g.targetSide i j) l) (Subtype.ext (g.source_target i j k l w hw).2.2)
  rw [hsrc, htgt] at hr
  unfold LocalMaximalityCurveCoefficient.localCoefficient
  rw [coordinates_eq, coordinates_eq, generator_transport g i j k l w hw]
  have h := coefficient_transport (d * toC (mfderiv Ic Ic (chart i k) ((chart i k).symm w) v)) d
    _ _ hd (hpos _ _ _).le hr
  rw [mul_div_cancel_left₀ _ hd] at h
  rw [h]
  rfl

theorem phase_unit (g : Generator) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ g.domain i j k l) : normSq (pullPhase (deriv (g.coordinate i j k l) w)) = 1 :=
  pullPhase_unit _ (deriv_ne_zero g i j k l w hw)

end Bolza.GeneratorChartTransport

run_cmd do
  for n in [``Bolza.GeneratorChartTransport.domain_open,
      ``Bolza.GeneratorChartTransport.written_eq,
      ``Bolza.GeneratorChartTransport.generator_mdiff,
      ``Bolza.GeneratorChartTransport.generator_transport,
      ``Bolza.GeneratorChartTransport.coefficient_law,
      ``Bolza.GeneratorChartTransport.phase_unit] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.GeneratorChartTransport.domain_open
#print axioms Bolza.GeneratorChartTransport.written_eq
#print axioms Bolza.GeneratorChartTransport.generator_mdiff
#print axioms Bolza.GeneratorChartTransport.generator_transport
#print axioms Bolza.GeneratorChartTransport.coefficient_law
#print axioms Bolza.GeneratorChartTransport.phase_unit
