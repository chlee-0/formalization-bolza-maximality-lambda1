/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HigherTrialEnergy
public import Bolza.GradientRegularity

@[expose] public section
noncomputable section
namespace Bolza.BeltramiTensor
open Complex Topology MeasureTheory
open scoped ENNReal Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Actual chart conjugation gives a real-linear tangent endomorphism. -/
def localTensor (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (mu : ℂ) : TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p where
  toFun v := (coordinates i k p hp).symm (mu * conj (coordinates i k p hp v))
  map_add' v w := by simp [map_add, mul_add]
  map_smul' r v := by
    apply (coordinates i k p hp).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal, RingHom.id_apply]
    ring

theorem coordinates_local (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (mu : ℂ) (v : TangentSpace Ic p) :
    coordinates i k p hp (localTensor i k p hp mu v) = mu * conj (coordinates i k p hp v) :=
  (coordinates i k p hp).apply_symm_apply _

/-- The conjugate covector phase has the correct tangent transformation. -/
theorem phase_multiplier (d : ℂ) (hd : d ≠ 0) :
    (conj ((‖d‖ : ℂ) / d)) ^ 2 * conj d = d := by
  have hc : conj d ≠ 0 := by
    intro h
    apply hd
    have hh := congrArg (conj : ℂ → ℂ) h
    simpa using hh
  have hn : (‖d‖ : ℂ) ^ 2 = conj d * d := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  rw [map_div₀, Complex.conj_ofReal]
  field_simp [hc]
  rw [hn]

theorem tangent_covariance (d mu z : ℂ) (hd : d ≠ 0) :
    (mu * (conj ((‖d‖ : ℂ) / d)) ^ 2) * conj (d * z) = d * (mu * conj z) := by
  calc
    _ = ((conj ((‖d‖ : ℂ) / d)) ^ 2 * conj d) * (mu * conj z) := by
      simp only [map_mul]
      ring
    _ = _ := by rw [phase_multiplier d hd]

theorem local_square (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (mu : ℂ) (v : TangentSpace Ic p) :
    localTensor i k p hp mu (localTensor i k p hp mu v) = ‖mu‖ ^ 2 • v := by
  apply (coordinates i k p hp).injective
  rw [coordinates_local, coordinates_local, map_smul]
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem local_selfadjoint (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (mu : ℂ) (rho : ℝ) (v w : TangentSpace Ic p) :
    metric i k p hp rho (localTensor i k p hp mu v) w =
      metric i k p hp rho v (localTensor i k p hp mu w) := by
  rw [metric_apply, metric_apply, coordinates_local, coordinates_local]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  <;> ring

theorem local_norm (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (mu : ℂ) (rho : ℝ) (v : TangentSpace Ic p) :
    metric i k p hp rho (localTensor i k p hp mu v) (localTensor i k p hp mu v) =
      ‖mu‖ ^ 2 * metric i k p hp rho v v := by
  rw [metric_apply, metric_apply, coordinates_local, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_mul, norm_conj, mul_pow]
  ring

theorem local_agree_values (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) (nu tau : ℂ)
    (hcompat : tau = nu * (conj (phase i j k l p)) ^ 2) :
    localTensor i k p hp nu = localTensor j l p hq tau := by
  ext v
  apply (coordinates j l p hq).injective
  rw [coordinates_change i j k l p hp hq, coordinates_local, coordinates_local,
    hcompat, coordinates_change i j k l p hp hq]
  exact (tangent_covariance (multiplier i j k l p) _ _ (multiplier_ne_zero i j k l p hp hq)).symm

variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)

include hc in
theorem local_agree (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    localTensor i k p hp (mu i k ⟨p, hp⟩) = localTensor j l p hq (mu j l ⟨p, hq⟩) :=
  local_agree_values i j k l p hp hq _ _ (hc i j k l p hp hq)

variable (C : MeasurableFrame.Cover)

/-- Selection on the actual Borel cells; agreement in every chart is proved below. -/
def tensor (p : Space) : TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p :=
  C.glue (fun j q => localTensor (C.side j) (C.kind j) q.val
    (C.sub_source j (subset_closure (C.cell_subset j q.property)))
    (mu (C.side j) (C.kind j) (C.cellLift j q))) p

set_option backward.isDefEq.respectTransparency false in
include hc in
theorem tensor_in_chart (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    tensor mu C p = localTensor i k p hp (mu i k ⟨p, hp⟩) := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  unfold tensor
  rw [C.glue_of_mem _ hj]
  exact local_agree mu hc (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p, hj⟩).property hp

include hc in
theorem tensor_independent (D : MeasurableFrame.Cover) (p : Space) : tensor mu C p = tensor mu D p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [tensor_in_chart mu hc C i k p hp, tensor_in_chart mu hc D i k p hp]

include hc in
theorem tensor_square (p : Space) (v : TangentSpace Ic p) :
    tensor mu C p (tensor mu C p v) = ‖BeltramiEnergy.selected C mu p‖ ^ 2 • v := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [tensor_in_chart mu hc C i k p hp, BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp]
  exact local_square i k p hp _ v

variable (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)

include hc hr in
theorem tensor_selfadjoint (p : Space) (v w : TangentSpace Ic p) :
    assembledMetric C rho p (tensor mu C p v) w = assembledMetric C rho p v (tensor mu C p w) := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [tensor_in_chart mu hc C i k p hp, assembledMetric_in_chart C rho hr i k p hp]
  exact local_selfadjoint i k p hp _ _ v w

include hc hr in
theorem tensor_norm (p : Space) (v : TangentSpace Ic p) :
    assembledMetric C rho p (tensor mu C p v) (tensor mu C p v) =
      ‖BeltramiEnergy.selected C mu p‖ ^ 2 * assembledMetric C rho p v v := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [tensor_in_chart mu hc C i k p hp, assembledMetric_in_chart C rho hr i k p hp,
    BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp]
  exact local_norm i k p hp _ _ v

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- Actual gradient coordinates expressed in the checked normalized covector. -/
theorem gradient_coordinates (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (coef : J → ℝ) (r : ℝ) (hr : 0 < r) :
    coordinates i k p hp (gradient i k p hp s a b c coef r) =
      (2 * ((1 / Real.sqrt r : ℝ) : ℂ)) * conj (coefficient i k p hp s a b c coef r) := by
  have h := GradientRegularity.local_gradient_formula s a b c i k (fun _ => r) (fun _ => hr)
    coef ⟨p, hp⟩
  rw [h, ContinuousLinearEquiv.apply_symm_apply]
  unfold FrameRegularity.component coefficient
  have htwo : conj (2 : ℂ) = 2 := by
    change conj ((2 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    <;> rfl
  simp [Complex.real_smul, htwo]
  <;> ring

/-- The actual local tensor action has the full nonlinear numerator. -/
theorem local_gradient_distortion (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (coef : J → ℝ) (r : ℝ) (hr : 0 < r) (nu : ℂ) :
    metric i k p hp r
      (gradient i k p hp s a b c coef r - localTensor i k p hp nu (gradient i k p hp s a b c coef r))
      (gradient i k p hp s a b c coef r - localTensor i k p hp nu (gradient i k p hp s a b c coef r)) =
      4 * ‖conj (coefficient i k p hp s a b c coef r) - nu * coefficient i k p hp s a b c coef r‖ ^ 2 := by
  rw [metric_apply, real_inner_self_eq_norm_sq, map_sub, coordinates_local,
    gradient_coordinates s a b c i k p hp coef r hr]
  have htwo : conj (2 : ℂ) = 2 := by
    change conj ((2 : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    <;> rfl
  have hconj : conj (2 * ((1 / Real.sqrt r : ℝ) : ℂ)) = 2 * ((1 / Real.sqrt r : ℝ) : ℂ) := by
    simp [htwo]
  rw [map_mul, hconj, conj_conj]
  have he (z : ℂ) : 2 * ((1 / Real.sqrt r : ℝ) : ℂ) * conj z -
      nu * (2 * ((1 / Real.sqrt r : ℝ) : ℂ) * z) =
      (2 * ((1 / Real.sqrt r : ℝ) : ℂ)) * (conj z - nu * z) := by ring
  rw [he, norm_mul, mul_pow]
  have hs : r * ‖2 * ((1 / Real.sqrt r : ℝ) : ℂ)‖ ^ 2 = 4 := by
    rw [norm_mul, mul_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hr.le]
    field_simp [ne_of_gt hr]
    <;> ring
  rw [← mul_assoc, hs]

include hc hr in
theorem gradient_density (hpos : ∀ i k p, 0 < rho i k p) (coef : J → ℝ) (p : Space) :
    assembledMetric C rho p
      (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p))
      (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p)) /
        (1 - ‖BeltramiEnergy.selected C mu p‖ ^ 2) = BeltramiEnergy.density C mu s a b c rho coef p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hr i k p hp, tensor_in_chart mu hc C i k p hp,
    IntrinsicTrial.gradient_in_chart s a b c C rho hr hpos coef i k p hp,
    BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp,
    BeltramiEnergy.density_in_chart C mu s a b c rho hr hpos hc coef i k p hp,
    local_gradient_distortion s a b c i k p hp coef _ (hpos _ _ _)]
  rfl

/-- A nonzero actual infinity tangent detects the conjugation direction. -/
theorem infinity_model :
    let v := (coordinates true .zero infinity infinity_chart).symm I
    coordinates true .zero infinity infinity_chart (localTensor true .zero infinity infinity_chart (I / 4) v) = 1 / 4 ∧
    localTensor true .zero infinity infinity_chart (I / 4)
      (localTensor true .zero infinity infinity_chart (I / 4) v) = (1 / 16 : ℝ) • v ∧
    metric true .zero infinity infinity_chart 4
      (localTensor true .zero infinity infinity_chart (I / 4) v)
      (localTensor true .zero infinity infinity_chart (I / 4) v) = 1 / 4 := by
  dsimp only
  constructor
  · rw [coordinates_local, ContinuousLinearEquiv.apply_symm_apply]
    norm_num
    ring_nf
    <;> norm_num
  constructor
  · rw [local_square]
    norm_num [norm_div]
  · rw [local_norm, metric_apply, ContinuousLinearEquiv.apply_symm_apply]
    norm_num [norm_div, Complex.inner]

/-- Nonzero tensor transport across the actual non-real reciprocal overlap. -/
theorem cross_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0) (p : Space)
      (hp : p ∈ (chart false (.graph A hA)).source)
      (hq : p ∈ (chart true (.graph B hB)).source),
      phase false true (.graph A hA) (.graph B hB) p = -I ∧
      localTensor false (.graph A hA) p hp (1 / 4) = localTensor true (.graph B hB) p hq (-1 / 4) ∧
      coordinates true (.graph B hB) p hq
        (localTensor false (.graph A hA) p hp (1 / 4)
          ((coordinates false (.graph A hA) p hp).symm 1)) = I / 8 := by
  obtain ⟨A, B, hA, hB, p, hp, hq, hd, hphase⟩ := FrameChange.nonreal_model
  refine ⟨A, B, hA, hB, p, hp, hq, hphase, ?_, ?_⟩
  · apply local_agree_values
    norm_num [hphase]
  · rw [coordinates_change false true (.graph A hA) (.graph B hB) p hp hq,
      coordinates_local, ContinuousLinearEquiv.apply_symm_apply, hd]
    norm_num
    <;> ring

/-- Local tensor action on the actual trial gradient, with its actual basepoint. -/
def localGradientSection (i : Bool) (k : Kind) (r : FrameRegularity.Patch i k → ℝ)
    (nu : FrameRegularity.Patch i k → ℂ) (coef : J → ℝ) (p : FrameRegularity.Patch i k) :
    TangentBundle Ic Space :=
  ⟨p.val, localTensor i k p.val p.property (nu p)
    (gradient i k p.val p.property s a b c coef (r p))⟩

def gradientInput (i : Bool) (k : Kind) (r : FrameRegularity.Patch i k → ℝ)
    (nu : FrameRegularity.Patch i k → ℂ) (coef : J → ℝ) (p : FrameRegularity.Patch i k) :
    TangentBundle Ic ℂ :=
  ⟨chart i k p.val, nu p * conj ((1 / Real.sqrt (r p) : ℝ) •
    ((FrameRegularity.component s a b c i k r 0 coef p : ℂ) +
      I * (FrameRegularity.component s a b c i k r 1 coef p : ℂ)))⟩

theorem localGradientSection_formula (i : Bool) (k : Kind) (r : FrameRegularity.Patch i k → ℝ)
    (hpos : ∀ p, 0 < r p) (nu : FrameRegularity.Patch i k → ℂ) (coef : J → ℝ)
    (p : FrameRegularity.Patch i k) :
    localGradientSection s a b c i k r nu coef p =
      tangentMap Ic Ic (chart i k).symm (gradientInput s a b c i k r nu coef p) := by
  unfold localGradientSection
  rw [GradientRegularity.local_gradient_formula s a b c i k r hpos coef p]
  change (⟨p.val, (coordinates i k p.val p.property).symm
    (nu p * conj (coordinates i k p.val p.property ((coordinates i k p.val p.property).symm _)))⟩ :
      TangentBundle Ic Space) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (⟨p.val, mfderiv Ic Ic (chart i k).symm (chart i k p.val)
      (nu p * conj ((1 / Real.sqrt (r p) : ℝ) •
        ((FrameRegularity.component s a b c i k r 0 coef p : ℂ) +
          I * (FrameRegularity.component s a b c i k r 1 coef p : ℂ))))⟩ : TangentBundle Ic Space) =
    ⟨(chart i k).symm (chart i k p.val), mfderiv Ic Ic (chart i k).symm (chart i k p.val)
      (nu p * conj ((1 / Real.sqrt (r p) : ℝ) •
        ((FrameRegularity.component s a b c i k r 0 coef p : ℂ) +
          I * (FrameRegularity.component s a b c i k r 1 coef p : ℂ))))⟩
  rw [(chart i k).left_inv p.property]

theorem gradientInput_continuous (i : Bool) (k : Kind) (r : FrameRegularity.Patch i k → ℝ)
    (hcont : Continuous r) (hpos : ∀ p, 0 < r p) (nu : FrameRegularity.Patch i k → ℂ)
    (hnu : Continuous nu) (coef : J → ℝ) : Continuous (gradientInput s a b c i k r nu coef) := by
  have hx : Continuous (fun p : FrameRegularity.Patch i k => chart i k p.val) :=
    (chart i k).continuousOn.domRestrict
  have hz := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph Ic).continuous.comp
    (GradientRegularity.modelInput_continuous s a b c i k r hcont hpos coef))
  exact (tangentBundleModelSpaceHomeomorph Ic).symm.continuous.comp
    (hx.prodMk (hnu.mul (Complex.continuous_conj.comp hz)))

theorem localGradientSection_continuous (i : Bool) (k : Kind) (r : FrameRegularity.Patch i k → ℝ)
    (hcont : Continuous r) (hpos : ∀ p, 0 < r p) (nu : FrameRegularity.Patch i k → ℂ)
    (hnu : Continuous nu) (coef : J → ℝ) : Continuous (localGradientSection s a b c i k r nu coef) := by
  have h := FrameRegularity.inverse_tangent_continuous i k (gradientInput s a b c i k r nu coef)
    (gradientInput_continuous s a b c i k r hcont hpos nu hnu coef) (fun _ => rfl)
  exact h.congr (fun p => (localGradientSection_formula s a b c i k r hpos nu coef p).symm)

def gradientSection (coef : J → ℝ) (p : Space) : TangentBundle Ic Space :=
  ⟨p, tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p)⟩

include hc hr in
theorem gradientSection_in_chart (hpos : ∀ i k p, 0 < rho i k p) (coef : J → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    gradientSection mu C rho s a b c coef p.val =
      localGradientSection s a b c i k (rho i k) (mu i k) coef p := by
  unfold gradientSection localGradientSection
  rw [tensor_in_chart mu hc C i k p.val p.property,
    IntrinsicTrial.gradient_in_chart s a b c C rho hr hpos coef i k p.val p.property]

include hc hr in
theorem gradientSection_continuous (hpos : ∀ i k p, 0 < rho i k p)
    (hcont : ∀ i k, Continuous (rho i k)) (hmu : ∀ i k, Continuous (mu i k)) (coef : J → ℝ) :
    Continuous (gradientSection mu C rho s a b c coef) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hlocal : Continuous (fun q : FrameRegularity.Patch i k =>
      gradientSection mu C rho s a b c coef q.val) :=
    (localGradientSection_continuous s a b c i k (rho i k) (hcont _ _) (hpos _ _)
      (mu i k) (hmu _ _) coef).congr
        (fun q => (gradientSection_in_chart mu hc C rho hr s a b c hpos coef i k q).symm)
  have hon : ContinuousOn (gradientSection mu C rho s a b c coef) (chart i k).source :=
    continuousOn_iff_continuous_domRestrict.mpr hlocal
  exact hon.continuousAt ((chart i k).open_source.mem_nhds hp)

include hc hr in
theorem gradientSection_measurable (hpos : ∀ i k p, 0 < rho i k p)
    (hcont : ∀ i k, Continuous (rho i k)) (hmu : ∀ i k, Continuous (mu i k)) (coef : J → ℝ) :
    @Measurable Space (TangentBundle Ic Space) inferInstance (borel _)
      (gradientSection mu C rho s a b c coef) := by
  letI : MeasurableSpace (TangentBundle Ic Space) := borel _
  letI : BorelSpace (TangentBundle Ic Space) := ⟨rfl⟩
  exact (gradientSection_continuous mu hc C rho hr s a b c hpos hcont hmu coef).measurable

include hc hr in
theorem gradient_metric_integrable (hpos : ∀ i k p, 0 < rho i k p)
    (vol : Measure Space) [IsFiniteMeasure vol] (hcont : ∀ i k, Continuous (rho i k))
    (hmu : ∀ i k, Measurable (mu i k)) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ i l p, ‖mu i l p‖ ≤ k) (coef : J → ℝ) :
    Integrable (fun p => assembledMetric C rho p
      (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p))
      (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p)) /
        (1 - ‖BeltramiEnergy.selected C mu p‖ ^ 2)) vol :=
  (BeltramiEnergy.density_integrable C mu s a b c rho hpos vol hcont hmu k hk hk1 hb coef).congr
    (Filter.Eventually.of_forall (fun p => (gradient_density mu hc C rho hr s a b c hpos coef p).symm))

include hc hr in
theorem gradient_metric_integral (hpos : ∀ i k p, 0 < rho i k p)
    (vol : Measure Space) [IsFiniteMeasure vol] (hcont : ∀ i k, Continuous (rho i k))
    (hmu : ∀ i k, Measurable (mu i k)) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ i l p, ‖mu i l p‖ ≤ k) (coef : J → ℝ) :
    BeltramiEnergy.form C mu s a b c rho hpos vol hcont hmu k hk hk1 hb coef coef =
      ∫ p, assembledMetric C rho p
        (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p))
        (IntrinsicTrial.gradient s a b c C rho coef p - tensor mu C p (IntrinsicTrial.gradient s a b c C rho coef p)) /
          (1 - ‖BeltramiEnergy.selected C mu p‖ ^ 2) ∂vol := by
  rw [BeltramiEnergy.form_diag]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun p => (gradient_density mu hc C rho hr s a b c hpos coef p).symm))

end Bolza.BeltramiTensor
