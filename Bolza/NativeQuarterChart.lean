/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GeneratorDensityInvariant
public import Bolza.T3NativeQuarter

/-! The native density and covector phase of the actual quarter turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.NativeQuarterChart

open Complex Topology Bundle GluedCurve CurveAtlas ChartTransport
open T3NativeQuarter GeneratorTransport
open GeneratorChartTransport (coordinates_eq)
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "Q" => GlobalQuarter.homeomorph

private theorem written_hasDeriv (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    HasDerivAt (written (chart i k) (chart i l) Q)
      (deriv (coordinateMap i k l) w) ((chart i k) ((chart i k).symm w)) := by
  change HasDerivAt (coordinateMap i k l) _ _
  rw [(chart i k).right_inv hw.1]
  exact (((coordinate_analytic i k l).contDiffAt
    ((coordinateDomain_open i k l).mem_nhds hw)).differentiableAt (by simp)).hasDerivAt

private theorem quarter_mdiff (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) :
    MDifferentiableAt C C Q ((chart i k).symm w) :=
  mdiff_of_written (chart i k) (chart i l) (chart_mem i k) (chart_mem i l) Q
    ((chart i k).symm w) ((chart i k).map_target hw.1) hw.2
    GlobalQuarter.homeomorph.continuous.continuousAt _ (written_hasDeriv i k l w hw)

private theorem quarter_transport (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) (v : TangentSpace C ((chart i k).symm w)) :
    toC (mfderiv C C (chart i l) (Q ((chart i k).symm w))
      (mfderiv C C Q ((chart i k).symm w) v)) =
      deriv (coordinateMap i k l) w * toC (mfderiv C C (chart i k) ((chart i k).symm w) v) :=
  chart_transport (chart i k) (chart i l) (chart_mem i k) (chart_mem i l) Q
    ((chart i k).symm w) ((chart i k).map_target hw.1) hw.2
    (quarter_mdiff i k l w hw) _ (written_hasDeriv i k l w hw) v

variable (G : WPNativeBolzaEvaluation.Geometry)

set_option maxHeartbeats 2000000 in
/-- The native densities on a genuine quarter chart pair satisfy the
Jacobian law for the actual map and derivative. -/
theorem density_eq (i : Bool) (k l : Kind) (w : ℂ) (hw : w ∈ coordinateDomain i k l) :
    G.rho i k ⟨(chart i k).symm w, (chart i k).map_target hw.1⟩ =
      G.rho i l ⟨Q ((chart i k).symm w), hw.2⟩ * ‖deriv (coordinateMap i k l) w‖ ^ 2 := by
  let p := (chart i k).symm w
  have hp : p ∈ (chart i k).source := (chart i k).map_target hw.1
  have hq : Q p ∈ (chart i l).source := hw.2
  let u := LocalConformalFrame.frame i k p hp 1 0
  have hmap : (realQuarter G : Space → Space) = Q := rfl
  have hreal : MDifferentiableAt P P Q p := by
    rw [← hmap]
    exact (realQuarter G).contMDiff.mdifferentiable (by simp) p
  have hunit := LocalMaximalityCurveCoefficient.rho_unit (g0 := G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled i k ⟨p, hp⟩
  have hiso := GeneratorDensityInvariant.complex_isometry (gC := G.metric)
    Q p (quarter_mdiff i k l w hw) hreal (T3NativeQuarter.metric G p) u u
  have hmetric := G.assembled (Q p) (mfderiv C C Q p u) (mfderiv C C Q p u)
  rw [FrameChange.assembledMetric_in_chart _ _ G.compatible i l _ hq,
    LocalConformalFrame.metric_apply] at hmetric
  have hc : LocalConformalFrame.coordinates i l (Q p) hq (mfderiv C C Q p u) =
      deriv (coordinateMap i k l) w := by
    rw [coordinates_eq, quarter_transport i k l w hw,
      ← coordinates_eq i k p hp, LocalConformalFrame.coordinates_frame]
    simp [Complex.coe_orthonormalBasisOneI]
  rw [hc, real_inner_self_eq_norm_sq] at hmetric
  change G.rho i k ⟨p, hp⟩ = G.rho i l ⟨Q p, hq⟩ * ‖deriv (coordinateMap i k l) w‖ ^ 2
  rw [hunit, ← hiso, hmetric]

/-- The same phase in a genuine quarter chart pair is unit and carries
the normalized conjugate coefficient of the transported tangent vector. -/
theorem coefficient_phase (i : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ coordinateDomain i k l) (v : TangentSpace C ((chart i k).symm w)) :
    normSq (pullPhase (deriv (coordinateMap i k l) w)) = 1 ∧
      LocalMaximalityCurveCoefficient.localCoefficient G.rho i k ((chart i k).symm w)
        ((chart i k).map_target hw.1) v =
      LocalMaximalityCurveCoefficient.localCoefficient G.rho i l
        (Q ((chart i k).symm w)) hw.2 (mfderiv C C Q ((chart i k).symm w) v) *
        pullPhase (deriv (coordinateMap i k l) w) := by
  let d := deriv (coordinateMap i k l) w
  have hr := density_eq G i k l w hw
  have hd : d ≠ 0 := by
    intro h
    change deriv (coordinateMap i k l) w = 0 at h
    simp [h] at hr
    exact (ne_of_gt (G.positive i k ⟨(chart i k).symm w, (chart i k).map_target hw.1⟩)) hr
  refine ⟨pullPhase_unit d hd, ?_⟩
  unfold LocalMaximalityCurveCoefficient.localCoefficient
  rw [coordinates_eq, coordinates_eq, quarter_transport i k l w hw]
  have h := coefficient_transport (d * toC (mfderiv C C (chart i k) ((chart i k).symm w) v)) d
    _ _ hd (G.positive _ _ _).le hr
  rw [mul_div_cancel_left₀ _ hd] at h
  rw [h] <;> rfl

end Bolza.NativeQuarterChart

#print axioms Bolza.NativeQuarterChart.density_eq
#print axioms Bolza.NativeQuarterChart.coefficient_phase
