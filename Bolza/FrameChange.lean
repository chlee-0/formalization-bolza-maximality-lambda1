/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.MeasurableFrame
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
namespace Bolza.FrameChange
open Complex Topology
open scoped ContDiff Manifold ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Actual coordinate change, with no extension outside its overlap asserted. -/
def transition (i j : Bool) (k l : Kind) : ℂ → ℂ :=
  (chart i k).symm.trans (chart j l)

variable (i j : Bool) (k l : Kind) (p : Space)
  (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)

include hp hq in
theorem overlap : chart i k p ∈ ((chart i k).symm.trans (chart j l)).source := by
  refine ⟨(chart i k).map_source hp, ?_⟩
  change (chart i k).symm (chart i k p) ∈ (chart j l).source
  rwa [(chart i k).left_inv hp]

include hp hq in
theorem differentiable_transition : DifferentiableAt ℂ (transition i j k l) (chart i k p) := by
  exact (((AnalyticAtlas.transition_analytic i j k l).differentiableOn (by simp)) _
    (overlap i j k l p hp hq)).differentiableAt
      (((chart i k).symm.trans (chart j l)).open_source.mem_nhds (overlap i j k l p hp hq))

/-- Complex scalar derivative of the actual analytic overlap. -/
def multiplier : ℂ := deriv (transition i j k l) (chart i k p)

/-- Real tangent coordinate maps are related by multiplication by the actual
complex transition derivative; this relation is derived, not a frame axiom. -/
theorem coordinates_change (v : TangentSpace Ic p) :
    coordinates j l p hq v = multiplier i j k l p * coordinates i k p hp v := by
  have he := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)
  have hf := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem j l)
  have h := mfderiv_comp_apply_of_eq (chart i k p) (hf.mdifferentiableAt hq)
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp)
    (coordinates i k p hp v)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (transition i j k l) (chart i k p) (coordinates i k p hp v) =
    coordinates j l p hq ((coordinates i k p hp).symm (coordinates i k p hp v)) at h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [(differentiable_transition i j k l p hp hq).fderiv_restrictScalars ℝ] at h
  change fderiv ℂ (transition i j k l) (chart i k p) (coordinates i k p hp v) = _ at h
  rw [fderiv_eq_deriv_mul] at h
  exact h.symm

include hp hq in
theorem multiplier_ne_zero : multiplier i j k l p ≠ 0 := by
  intro hz
  have h := coordinates_change i j k l p hp hq ((coordinates j l p hq).symm 1)
  rw [ContinuousLinearEquiv.apply_symm_apply, hz, zero_mul] at h
  exact one_ne_zero h

/-- The unit factor for covectors from the i chart to the j chart. -/
def phase : ℂ := (‖multiplier i j k l p‖ : ℂ) / multiplier i j k l p

include hp hq in
theorem phase_norm : ‖phase i j k l p‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (multiplier_ne_zero i j k l p hp hq))

include hp hq in
theorem phase_unit : Complex.normSq (phase i j k l p) = 1 := by
  rw [← Complex.sq_norm, phase_norm i j k l p hp hq]
  norm_num

lemma inner_multiply (d z w : ℂ) :
    inner ℝ (d * z) (d * w) = ‖d‖ ^ 2 * inner ℝ z w := by
  rw [Complex.sq_norm]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  <;> ring

/-- g=rho |dz|² fixes the squared-Jacobian density compatibility law. -/
theorem metric_agree (rho tau : ℝ)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) (v w : TangentSpace Ic p) :
    metric i k p hp rho v w = metric j l p hq tau v w := by
  rw [metric_apply, metric_apply, coordinates_change i j k l p hp hq v,
    coordinates_change i j k l p hp hq w, inner_multiply, hcompat]
  ring

theorem sqrt_density (rho tau : ℝ) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    Real.sqrt rho = Real.sqrt tau * ‖multiplier i j k l p‖ := by
  rw [hcompat, Real.sqrt_mul htau.le, Real.sqrt_sq (norm_nonneg _)]

/-- Exact frame change in the old tangent coordinates. -/
theorem frame_coordinates (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) (a : Fin 2) :
    coordinates i k p hp (frame j l p hq tau a) =
      phase i j k l p * coordinates i k p hp (frame i k p hp rho a) := by
  have h := coordinates_change i j k l p hp hq (frame j l p hq tau a)
  rw [coordinates_frame] at h
  rw [coordinates_frame, phase]
  simp only [Complex.real_smul] at h ⊢
  have hs := sqrt_density i j k l p rho tau htau hcompat
  have hri := ne_of_gt (Real.sqrt_pos.mpr hrho)
  have hrj := ne_of_gt (Real.sqrt_pos.mpr htau)
  have hd := multiplier_ne_zero i j k l p hp hq
  rw [hs] at hri ⊢
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  apply (mul_left_cancel₀ hd)
  rw [← h]
  have hdn : (‖multiplier i j k l p‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hd)
  have hrjC : (Real.sqrt tau : ℂ) ≠ 0 := by
    exact_mod_cast hrj
  field_simp [hdn]
  <;> simp [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  <;> field_simp [hrjC]
  <;> ring

theorem frame_zero (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    frame j l p hq tau 0 = (phase i j k l p).re • frame i k p hp rho 0 +
      (phase i j k l p).im • frame i k p hp rho 1 := by
  apply (coordinates i k p hp).injective
  rw [frame_coordinates i j k l p hp hq rho tau hrho htau hcompat]
  simp only [map_add, map_smul, coordinates_frame, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem frame_one (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    frame j l p hq tau 1 = -(phase i j k l p).im • frame i k p hp rho 0 +
      (phase i j k l p).re • frame i k p hp rho 1 := by
  apply (coordinates i k p hp).injective
  rw [frame_coordinates i j k l p hp hq rho tau hrho htau hcompat]
  simp only [map_add, map_smul, coordinates_frame, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Actual trial covectors transform by the derived unit phase. -/
theorem coefficient_change {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
    (coef : J → ℝ) (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    coefficient j l p hq s a b c coef tau =
      phase i j k l p * coefficient i k p hp s a b c coef rho := by
  rw [coefficient, frame_zero i j k l p hp hq rho tau hrho htau hcompat,
    frame_one i j k l p hp hq rho tau hrho htau hcompat]
  simp only [map_add, map_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, coefficient]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem coefficient_norm {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
    (coef : J → ℝ) (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hcompat : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    ‖coefficient j l p hq s a b c coef tau‖ = ‖coefficient i k p hp s a b c coef rho‖ := by
  rw [coefficient_change i j k l p hp hq s a b c coef rho tau hrho htau hcompat,
    norm_mul, phase_norm i j k l p hp hq, one_mul]

/-- Compatibility of specified local densities, with the actual overlap
Jacobian. This does not supply curvature, volume or a physical density. -/
def Compatible (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) : Prop :=
  ∀ i j k l p (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source),
    rho i k ⟨p, hp⟩ = rho j l ⟨p, hq⟩ * ‖multiplier i j k l p‖ ^ 2

def selectedDensity (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) :
    ∀ j, FrameRegularity.Patch (C.side j) (C.kind j) → ℝ :=
  fun j => rho (C.side j) (C.kind j)

/-- The selected local bilinear forms give a pointwise fiber metric. -/
def assembledMetric (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (p : Space) :
    TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p →ₗ[ℝ] ℝ :=
  C.glue (fun j q => metric (C.side j) (C.kind j) q.val (C.sub_source j (subset_closure (C.cell_subset j q.property)))
    (rho (C.side j) (C.kind j) (C.cellLift j q))) p

set_option backward.isDefEq.respectTransparency false in
theorem assembledMetric_in_chart (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hc : Compatible rho)
    (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    assembledMetric C rho p = metric i k p hp (rho i k ⟨p, hp⟩) := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  unfold assembledMetric
  rw [C.glue_of_mem _ hj]
  ext v w
  exact metric_agree (C.side j) i (C.kind j) k p (C.cellLift j ⟨p, hj⟩).property hp
    _ _ (hc _ _ _ _ _ _ _) v w

theorem assembledMetric_independent (C D : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hc : Compatible rho) (p : Space) :
    assembledMetric C rho p = assembledMetric D rho p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hc i k p hp,
    assembledMetric_in_chart D rho hc i k p hp]

theorem assembledMetric_positive (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hc : Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (p : Space) (v : TangentSpace Ic p) (hv : v ≠ 0) :
    0 < assembledMetric C rho p v v := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hc i k p hp]
  exact metric_positive i k p hp _ (hpos _ _ _) v hv

/-- The actual Borel fields are orthonormal for the same compatible fiber
metric, rather than only for independently selected cell forms. -/
theorem assembled_orthonormal (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hc : Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (p : Space) (a b : Fin 2) :
    assembledMetric C rho p (C.field (selectedDensity C rho) a p)
      (C.field (selectedDensity C rho) b p) = if a = b then 1 else 0 := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [assembledMetric_in_chart C rho hc (C.side j) (C.kind j) p
    (C.cellLift j ⟨p, hj⟩).property]
  exact C.orthonormal_on_cell (selectedDensity C rho) (fun j q => hpos _ _ q) hj a b

/- The derived phase feeds the existing Q1 algebra with the required inverse
square phase for the Beltrami coefficient. No transport law is assumed here. -/
include hp hq in
theorem variation_phase (mu u v : ℂ) :
    (mu * (conj (phase i j k l p)) ^ 2) *
      (u * phase i j k l p) * (v * phase i j k l p) = mu * u * v :=
  FormPullback.phase_variation _ mu u v (phase_unit i j k l p hp hq)

/-- On genuine cross-copy graph-chart intersections the scalar derivative
is the reciprocal-map derivative, including its sign. -/
theorem graph_multiplier (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0)
    (p : Space) (hp : p ∈ (chart false (.graph A hA)).source)
    (hq : p ∈ (chart true (.graph B hB)).source)
    (hx : chart false (.graph A hA) p ≠ 0) :
    multiplier false true (.graph A hA) (.graph B hB) p =
      -1 / (chart false (.graph A hA) p) ^ 2 := by
  have ht := overlap false true (.graph A hA) (.graph B hB) p hp hq
  have he : transition false true (.graph A hA) (.graph B hB) =ᶠ[𝓝 (chart false (.graph A hA) p)]
      (fun z : ℂ => 1 / z) := by
    filter_upwards [((chart false (.graph A hA)).symm.trans
      (chart true (.graph B hB))).open_source.mem_nhds ht] with z hz
    change ((chart false (.graph A hA)).symm.trans (chart true (.graph B hB))) z = _
    rw [AnalyticAtlas.transition_formula false true (.graph A hA) (.graph B hB) z hz]
    simp [AnalyticAtlas.expression, coordinate, AnalyticAtlas.move, parameter,
      UnbranchedChart.parametrization, InfinityChart.toInfinity]
  exact he.deriv_eq.trans (ChartPullback.inversion_derivative _ hx).deriv

/-- Nontrivial actual overlap: x=4 gives d=-1/16 and phase=-1. The
positive densities 1 and 256 obey the exact local compatibility law there. -/
theorem reciprocal_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0) (p : Space)
      (hp : p ∈ (chart false (.graph A hA)).source)
      (hq : p ∈ (chart true (.graph B hB)).source),
      multiplier false true (.graph A hA) (.graph B hB) p = -1 / 16 ∧
      phase false true (.graph A hA) (.graph B hB) p = -1 ∧
      (1 : ℝ) = 256 * ‖multiplier false true (.graph A hA) (.graph B hB) p‖ ^ 2 ∧
      metric false (.graph A hA) p hp 1 = metric true (.graph B hB) p hq 256 := by
  obtain ⟨q, hx, hid⟩ := GluedCurve.overlap_model
  let A : Affine := q.val
  let B : Affine := (overlapHomeomorph q).val
  have hxA : A.val.1 = 4 := hx
  have hxB : B.val.1 = 1 / 4 := by
    change (InfinityChart.toInfinity A.val).1 = _
    simp [InfinityChart.toInfinity, hxA]
  have hA : A.val.2 ≠ 0 := by
    intro h
    have hc := A.property
    change A.val.2 ^ 2 = A.val.1 ^ 5 - A.val.1 at hc
    rw [h, hxA] at hc
    norm_num [InfinityChart.curve] at hc
  have hB : B.val.2 ≠ 0 := by
    intro h
    have hc := B.property
    change B.val.2 ^ 2 = B.val.1 ^ 5 - B.val.1 at hc
    rw [h, hxB] at hc
    norm_num [InfinityChart.curve] at hc
  have hAm : A ∈ locus (.graph A hA) := (UnbranchedChart.center_mem _ _ A.property hA).2
  have hBm : B ∈ locus (.graph B hB) := (UnbranchedChart.center_mem _ _ B.property hB).2
  have hp : inclusion false A ∈ (chart false (.graph A hA)).source := by
    rw [chart_source]; exact ⟨A, hAm, rfl⟩
  have hq : inclusion false A ∈ (chart true (.graph B hB)).source := by
    rw [hid, chart_source]; exact ⟨B, hBm, rfl⟩
  have hz : chart false (.graph A hA) (inclusion false A) = 4 := by
    rw [chart_apply, affine_at (.graph A hA) ⟨A, hAm⟩]
    exact hxA
  have hd : multiplier false true (.graph A hA) (.graph B hB) (inclusion false A) = -1 / 16 := by
    rw [graph_multiplier A B hA hB _ hp hq (by rw [hz]; norm_num), hz]
    norm_num
  have hnorm : ‖multiplier false true (.graph A hA) (.graph B hB) (inclusion false A)‖ = 1 / 16 := by
    rw [hd]
    norm_num
  have hcompat : (1 : ℝ) = 256 * ‖multiplier false true (.graph A hA) (.graph B hB)
      (inclusion false A)‖ ^ 2 := by rw [hnorm]; norm_num
  refine ⟨A, B, hA, hB, inclusion false A, hp, hq, hd, ?_, hcompat, ?_⟩
  · rw [phase, hnorm, hd]; norm_num
  · ext v w
    exact metric_agree false true (.graph A hA) (.graph B hB) _ hp hq 1 256 hcompat v w

/-- A genuinely non-real transition detects the covector phase direction:
x=1+i gives d=i/2, hence q=-i. -/
theorem nonreal_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0) (p : Space)
      (_hp : p ∈ (chart false (.graph A hA)).source)
      (_hq : p ∈ (chart true (.graph B hB)).source),
      multiplier false true (.graph A hA) (.graph B hB) p = Complex.I / 2 ∧
      phase false true (.graph A hA) (.graph B hB) p = -Complex.I := by
  let z : ℂ := 1 + Complex.I
  let y : ℂ := Complex.exp (Complex.log (z ^ 5 - z) / 2)
  have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hn : z ^ 5 - z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [z, pow_succ, Complex.mul_re, Complex.mul_im] at this
  have hy : y ≠ 0 := Complex.exp_ne_zero _
  have hcurve : y ^ 2 = z ^ 5 - z := by
    rw [show y = Complex.exp (Complex.log (z ^ 5 - z) / 2) from rfl, pow_two, ← Complex.exp_add]
    convert Complex.exp_log hn using 1 <;> congr 1 <;> ring
  let A : Affine := ⟨(z, y), hcurve⟩
  let B : Affine := ⟨InfinityChart.toInfinity A.val,
    (InfinityChart.forward_curve A.val ⟨A.property, hz⟩).1⟩
  have hB : B.val.2 ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hy) (pow_ne_zero 3 hz)
  have he : inclusion false A = inclusion true B := GluedCurve.glued_overlap ⟨A, hz⟩
  have hAm : A ∈ locus (.graph A hy) := (UnbranchedChart.center_mem _ _ A.property hy).2
  have hBm : B ∈ locus (.graph B hB) := (UnbranchedChart.center_mem _ _ B.property hB).2
  have hp : inclusion false A ∈ (chart false (.graph A hy)).source := by
    rw [chart_source]; exact ⟨A, hAm, rfl⟩
  have hq : inclusion false A ∈ (chart true (.graph B hB)).source := by
    rw [he, chart_source]; exact ⟨B, hBm, rfl⟩
  have hx : chart false (.graph A hy) (inclusion false A) = z := by
    rw [chart_apply, affine_at (.graph A hy) ⟨A, hAm⟩]; rfl
  have hd : multiplier false true (.graph A hy) (.graph B hB) (inclusion false A) = Complex.I / 2 := by
    rw [graph_multiplier A B hy hB _ hp hq (by rw [hx]; exact hz), hx]
    apply Complex.ext <;>
      norm_num [z, pow_succ, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply]
  refine ⟨A, B, hy, hB, inclusion false A, hp, hq, hd, ?_⟩
  rw [phase, hd]
  apply Complex.ext <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]

end Bolza.FrameChange
