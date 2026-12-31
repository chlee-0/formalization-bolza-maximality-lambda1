/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.IntrinsicTrial

@[expose] public section
noncomputable section
namespace Bolza.GradientRegularity
open Complex Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open GluedCurve CurveAtlas FrameChange
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- The local gradient in terms of actual orthonormal directional components. -/
theorem local_gradient_formula (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ p, 0 < rho p) (coef : J → ℝ) (p : FrameRegularity.Patch i k) :
    LocalConformalFrame.gradient i k p.val p.property s a b c coef (rho p) =
      (LocalConformalFrame.coordinates i k p.val p.property).symm
        ((1 / Real.sqrt (rho p) : ℝ) •
          ((FrameRegularity.component s a b c i k rho 0 coef p : ℂ) +
            Complex.I * (FrameRegularity.component s a b c i k rho 1 coef p : ℂ))) := by
  unfold FrameRegularity.component LocalConformalFrame.gradient
  rw [LocalConformalFrame.differential_frame, LocalConformalFrame.differential_frame]
  apply congrArg (LocalConformalFrame.coordinates i k p.val p.property).symm
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_mul]
  have hs : (1 / Real.sqrt (rho p) : ℝ) ^ 2 = 1 / rho p := by
    rw [div_pow, one_pow, Real.sq_sqrt (hpos p).le]
  have hsc : ((1 / Real.sqrt (rho p) : ℝ) : ℂ) ^ 2 = ((1 / rho p : ℝ) : ℂ) := by
    exact_mod_cast hs
  rw [← hsc]
  ring

/-- The bundle-valued local classical gradient retains its actual basepoint. -/
def localSection (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (coef : J → ℝ) (p : FrameRegularity.Patch i k) : TangentBundle Ic Space :=
  ⟨p.val, LocalConformalFrame.gradient i k p.val p.property s a b c coef (rho p)⟩

def modelInput (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (coef : J → ℝ) (p : FrameRegularity.Patch i k) : TangentBundle Ic ℂ :=
  ⟨chart i k p.val, (1 / Real.sqrt (rho p) : ℝ) •
    ((FrameRegularity.component s a b c i k rho 0 coef p : ℂ) +
      Complex.I * (FrameRegularity.component s a b c i k rho 1 coef p : ℂ))⟩

theorem localSection_formula (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ p, 0 < rho p) (coef : J → ℝ) (p : FrameRegularity.Patch i k) :
    localSection s a b c i k rho coef p =
      tangentMap Ic Ic (chart i k).symm (modelInput s a b c i k rho coef p) := by
  unfold localSection
  rw [local_gradient_formula s a b c i k rho hpos coef p]
  change (⟨p.val, mfderiv Ic Ic (chart i k).symm (chart i k p.val) _⟩ : TangentBundle Ic Space) =
    ⟨(chart i k).symm (chart i k p.val), mfderiv Ic Ic (chart i k).symm (chart i k p.val) _⟩
  rw [(chart i k).left_inv p.property]
  rfl

theorem modelInput_continuous (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (coef : J → ℝ) :
    Continuous (modelInput s a b c i k rho coef) := by
  have hx : Continuous (fun p : FrameRegularity.Patch i k => chart i k p.val) :=
    (chart i k).continuousOn.domRestrict
  have hs : Continuous (fun p : FrameRegularity.Patch i k => (1 / Real.sqrt (rho p) : ℝ)) :=
    continuous_const.div hcont.sqrt (fun p => ne_of_gt (Real.sqrt_pos.mpr (hpos p)))
  have hu := FrameRegularity.component_continuous s a b c i k rho hcont hpos 0 coef
  have hv := FrameRegularity.component_continuous s a b c i k rho hcont hpos 1 coef
  have hz := (Complex.continuous_ofReal.comp hu).add
    ((Complex.continuous_ofReal.comp hv).const_mul Complex.I)
  exact (tangentBundleModelSpaceHomeomorph Ic).symm.continuous.comp
    (hx.prodMk (hs.smul hz))

theorem localSection_continuous (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hcont : Continuous rho) (hpos : ∀ p, 0 < rho p) (coef : J → ℝ) :
    Continuous (localSection s a b c i k rho coef) := by
  have ht := FrameRegularity.inverse_tangent_continuous i k (modelInput s a b c i k rho coef)
    (modelInput_continuous s a b c i k rho hcont hpos coef) (fun _ => rfl)
  exact ht.congr (fun p => (localSection_formula s a b c i k rho hpos coef p).symm)

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

def gradientSection (coef : J → ℝ) (p : Space) : TangentBundle Ic Space :=
  ⟨p, IntrinsicTrial.gradient s a b c C rho coef p⟩

variable (hc : Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)

include hc hpos in
theorem section_in_chart (coef : J → ℝ) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    gradientSection s a b c C rho coef p.val = localSection s a b c i k (rho i k) coef p := by
  unfold gradientSection localSection
  rw [IntrinsicTrial.gradient_in_chart s a b c C rho hc hpos coef i k p.val p.property]

variable (hcont : ∀ i k, Continuous (rho i k))

include hc hpos hcont in
theorem section_continuous (coef : J → ℝ) : Continuous (gradientSection s a b c C rho coef) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hlocal : Continuous (fun q : FrameRegularity.Patch i k => gradientSection s a b c C rho coef q.val) :=
    (localSection_continuous s a b c i k (rho i k) (hcont i k) (hpos i k) coef).congr
      (fun q => (section_in_chart s a b c C rho hc hpos coef i k q).symm)
  have hon : ContinuousOn (gradientSection s a b c C rho coef) (chart i k).source :=
    continuousOn_iff_continuous_domRestrict.mpr hlocal
  exact hon.continuousAt ((chart i k).open_source.mem_nhds hp)

include hc hpos hcont in
theorem section_measurable (coef : J → ℝ) :
    @Measurable Space (TangentBundle Ic Space) inferInstance (borel _) (gradientSection s a b c C rho coef) := by
  letI : MeasurableSpace (TangentBundle Ic Space) := borel _
  letI : BorelSpace (TangentBundle Ic Space) := ⟨rfl⟩
  exact (section_continuous s a b c C rho hc hpos hcont coef).measurable

/-- Full local metric pairing, with both actual gradients and coefficients. -/
theorem local_metric_pair (i : Bool) (k : Kind) (rho : FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ p, 0 < rho p) (u v : J → ℝ) (p : FrameRegularity.Patch i k) :
    LocalConformalFrame.metric i k p.val p.property (rho p)
      (LocalConformalFrame.gradient i k p.val p.property s a b c u (rho p))
      (LocalConformalFrame.gradient i k p.val p.property s a b c v (rho p)) =
      4 * inner ℝ (LocalConformalFrame.coefficient i k p.val p.property s a b c u (rho p))
        (LocalConformalFrame.coefficient i k p.val p.property s a b c v (rho p)) := by
  rw [LocalConformalFrame.metric_apply,
    local_gradient_formula s a b c i k rho hpos u p,
    local_gradient_formula s a b c i k rho hpos v p]
  simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, real_inner_smul_right]
  have hs : rho p * (1 / Real.sqrt (rho p)) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (hpos p).le]
    exact mul_one_div_cancel (ne_of_gt (hpos p))
  calc
    _ = (rho p * (1 / Real.sqrt (rho p)) ^ 2) * inner ℝ
        ((FrameRegularity.component s a b c i k rho 0 u p : ℂ) +
          Complex.I * (FrameRegularity.component s a b c i k rho 1 u p : ℂ))
        ((FrameRegularity.component s a b c i k rho 0 v p : ℂ) +
          Complex.I * (FrameRegularity.component s a b c i k rho 1 v p : ℂ)) := by ring
    _ = _ := by
      rw [hs, one_mul]
      change inner ℝ
        ((FrameRegularity.component s a b c i k rho 0 u p : ℂ) +
          Complex.I * (FrameRegularity.component s a b c i k rho 1 u p : ℂ))
        ((FrameRegularity.component s a b c i k rho 0 v p : ℂ) +
          Complex.I * (FrameRegularity.component s a b c i k rho 1 v p : ℂ)) =
        4 * inner ℝ
          ((1 / 2 : ℂ) * ((FrameRegularity.component s a b c i k rho 0 u p : ℂ) -
            Complex.I * (FrameRegularity.component s a b c i k rho 1 u p : ℂ)))
          ((1 / 2 : ℂ) * ((FrameRegularity.component s a b c i k rho 0 v p : ℂ) -
            Complex.I * (FrameRegularity.component s a b c i k rho 1 v p : ℂ)))
      simp [Complex.inner, Complex.mul_re, Complex.mul_im]
      <;> ring

/-- Actual metric pairing of the two globally constructed trial gradients. -/
def metricPair (u v : J → ℝ) (p : Space) : ℝ :=
  assembledMetric C rho p (IntrinsicTrial.gradient s a b c C rho u p)
    (IntrinsicTrial.gradient s a b c C rho v p)

include hc hpos in
theorem metricPair_eq (u v : J → ℝ) (p : Space) :
    metricPair s a b c C rho u v p =
      4 * inner ℝ (C.coefficient (selectedDensity C rho) s a b c u p)
        (C.coefficient (selectedDensity C rho) s a b c v p) := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [metricPair, assembledMetric_in_chart C rho hc (C.side j) (C.kind j) p
    (C.cellLift j ⟨p, hj⟩).property,
    IntrinsicTrial.gradient_of_mem s a b c C rho u hj,
    IntrinsicTrial.gradient_of_mem s a b c C rho v hj,
    C.coefficient_of_mem (selectedDensity C rho) s a b c u hj,
    C.coefficient_of_mem (selectedDensity C rho) s a b c v hj]
  exact local_metric_pair s a b c (C.side j) (C.kind j) (rho (C.side j) (C.kind j))
    (hpos _ _) u v (C.cellLift j ⟨p, hj⟩)

include hc hpos in
theorem metricPair_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) (p : Space) :
    metricPair s a b c C rho u v p = metricPair s a b c D rho u v p := by
  unfold metricPair
  rw [assembledMetric_independent C D rho hc p,
    IntrinsicTrial.gradient_independent s a b c C rho hc hpos D u p,
    IntrinsicTrial.gradient_independent s a b c C rho hc hpos D v p]

variable (vol : Measure Space) [IsFiniteMeasure vol]

include hc hpos hcont in
theorem metricPair_integrable (u v : J → ℝ) : Integrable (metricPair s a b c C rho u v) vol := by
  have hu := C.coefficient_memLp (selectedDensity C rho) s a b c vol
    (fun j => hcont _ _) (fun j p => hpos _ _ p) u 2
  have hv := C.coefficient_memLp (selectedDensity C rho) s a b c vol
    (fun j => hcont _ _) (fun j p => hpos _ _ p) v 2
  have hi := (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).const_mul 4
  apply hi.congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hp hq
  rw [hp, hq]
  exact (metricPair_eq s a b c C rho hc hpos u v p).symm

include hc hpos hcont in
theorem referenceForm_integral (u v : J → ℝ) :
    IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u v =
      ∫ p, metricPair s a b c C rho u v p ∂vol := by
  rw [IntrinsicTrial.referenceForm, NonlinearForm.integralForm_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun p =>
    (metricPair_eq s a b c C rho hc hpos u v p).symm))

/-- A genuine nonconstant actual source trial has a continuous local gradient
section on the actual infinity chart with the specified positive density four. -/
theorem local_model :
    Continuous (localSection Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j)
      true .zero (fun _ => 4) (fun _ => 1)) ∧
    (localSection Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j)
      true .zero (fun _ => 4) (fun _ => 1) ⟨infinity, infinity_chart⟩).proj = infinity := by
  exact ⟨localSection_continuous _ _ _ _ _ _ _ continuous_const (by intro p; norm_num) _, rfl⟩

end Bolza.GradientRegularity
