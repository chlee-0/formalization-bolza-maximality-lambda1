/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.T3AxialBaseline
public import Bolza.ThinPartSourceSmooth
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! Conformal uniqueness from the curvature equation on the actual closed curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberConformalUniqueness

open Bundle GluedCurve MeasureTheory
open scoped ContDiff Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "reg" => ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
  G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
    G.projection G.quotient G.projection_eq)
local notation "μ" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient

set_option backward.isDefEq.respectTransparency false in
/-- The native nonnegative Laplacian of a smooth scalar in the real source atlas. -/
def laplacian (u : Space → ℝ) : Space → ℝ := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact ThinPartSourceSmooth.laplacian G.group G.disjoint G.quotient u

private theorem load_neg (t : ℝ) (ht : t ≠ 0) : (1 - Real.exp (2 * t)) * t < 0 := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) h
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))) h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth log ratio of two curvature −1 metrics vanishes when its curvature
equation holds for the native Laplacian. The full strong domain supplies the
test by the ratio itself. -/
theorem eq_zero_of_curvature_equation (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Space → ℝ) (hu : ContMDiff P IR ∞ u)
    (hEq : ∀ p, laplacian G u p = 1 - Real.exp (2 * u p)) : u = 0 := by
  letI : RiemannianBundle (fun p : Space => TangentSpace P p) := gR
  letI : IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) := reg
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  haveI : Measure.IsOpenPosMeasure μ := ⟨fun U hU hn => ne_of_gt
    (ThinPartSourceVolume.metricVolume_open_positive G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG U hU hn)⟩
  let f := ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u hu
  let x : Lp ℝ 2 μ := f
  let y : Lp ℝ 2 μ := ThinPartSourceOperator.laplace G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A f
  have hValue : (x : Space → ℝ) =ᵐ[μ] u := by
    change ∀ᵐ p ∂μ, (f : Lp ℝ 2 μ) p = u p
    rw [ThinPartSourceSmooth.element_value]
    exact ThinPartSourceSmooth.value_ae G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG u hu
  have hLap : (y : Space → ℝ) =ᵐ[μ] fun p => 1 - Real.exp (2 * u p) := by
    filter_upwards [ThinPartSourceSmooth.laplace_ae G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u hu] with p hp
    exact hp.trans (hEq p)
  let load := fun p => (1 - Real.exp (2 * u p)) * u p
  have hPair : (fun p => inner ℝ (y p) (x p)) =ᵐ[μ] load := by
    filter_upwards [hValue, hLap] with p hp hq
    simp only [Real.inner_apply, hp, hq, load, mul_comm]
  have hEnergy : 0 ≤ inner ℝ y x := by
    change 0 ≤ inner ℝ (ThinPartSourceOperator.laplace G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A f) (f : Lp ℝ 2 μ)
    rw [ThinPartSourceSmooth.energy_formula G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A u hu]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hInt : Integrable load μ := (L2.integrable_inner (𝕜 := ℝ) y x).congr hPair
  have hNonpos (p : Space) : load p ≤ 0 := by
    by_cases hp : u p = 0
    · simp [load, hp]
    · exact (load_neg (u p) hp).le
  have hZero : (∫ p, load p ∂μ) = 0 := by
    refine le_antisymm (integral_nonpos_of_ae (ae_of_all μ hNonpos)) ?_
    rw [← integral_congr_ae hPair, ← L2.inner_def]
    exact hEnergy
  have hNegZero : (fun p => -load p) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ (fun p => neg_nonneg.mpr (hNonpos p))) hInt.neg).mp (by
        rw [integral_neg, hZero, neg_zero])
  have hAE : u =ᵐ[μ] 0 := by
    filter_upwards [hNegZero] with p hp
    change -load p = 0 at hp
    by_contra hn
    exact (ne_of_lt (load_neg (u p) hn)) (neg_eq_zero.mp hp)
  exact (hu.continuous.ae_eq_iff_eq μ continuous_const).mp hAE

end Bolza.NativeChamberConformalUniqueness

#print axioms Bolza.NativeChamberConformalUniqueness.laplacian
#print axioms Bolza.NativeChamberConformalUniqueness.eq_zero_of_curvature_equation
