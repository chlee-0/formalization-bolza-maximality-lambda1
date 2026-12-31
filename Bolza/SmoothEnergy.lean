/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SmoothFrame

@[expose] public section
noncomputable section
namespace Bolza.SmoothEnergy
open Complex Topology MeasureTheory
open scoped ContDiff Manifold ENNReal ComplexConjugate
open GluedCurve CurveAtlas FrameChange SmoothFrame
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Metric dual of an actual real covector, using the existing inverse chart derivative. -/
def localGradient (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (D : TangentSpace Ic p →L[ℝ] ℝ) : TangentSpace Ic p :=
  (LocalConformalFrame.coordinates i k p hp).symm ((1/rho : ℝ) •
    ((D ((LocalConformalFrame.coordinates i k p hp).symm 1) : ℂ) +
      Complex.I * (D ((LocalConformalFrame.coordinates i k p hp).symm Complex.I) : ℂ)))

theorem localGradient_pairing (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (hr : 0 < rho) (D : TangentSpace Ic p →L[ℝ] ℝ) (v : TangentSpace Ic p) :
    LocalConformalFrame.metric i k p hp rho (localGradient i k p hp rho D) v = D v := by
  let e := LocalConformalFrame.coordinates i k p hp
  let d := D.comp e.symm.toContinuousLinearMap
  have hd : D v = d (e v) := by simp [d]
  rw [hd, LocalConformalFrame.metric_apply, localGradient, ContinuousLinearEquiv.apply_symm_apply,
    real_inner_smul_left]
  have hz : e v = (e v).re • (1 : ℂ) + (e v).im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_rhs => rw [hz, map_add, map_smul, map_smul]
  simp [d, e, Complex.inner, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  field_simp [ne_of_gt hr]
  <;> ring

theorem localGradient_unique (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (hr : 0 < rho) (D : TangentSpace Ic p →L[ℝ] ℝ) (v : TangentSpace Ic p)
    (hv : ∀ w, LocalConformalFrame.metric i k p hp rho v w = D w) :
    v = localGradient i k p hp rho D := by
  by_contra hne
  have hpos := LocalConformalFrame.metric_positive i k p hp rho hr
    (v-localGradient i k p hp rho D) (sub_ne_zero.mpr hne)
  have hz : LocalConformalFrame.metric i k p hp rho
      (v-localGradient i k p hp rho D) (v-localGradient i k p hp rho D) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, hv, localGradient_pairing i k p hp rho hr D, sub_self]
  linarith

/-- The existing frame scaling cancels rho, rather than rho squared. -/
theorem covector_density (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (hr : 0 < rho) (D : TangentSpace Ic p →L[ℝ] ℝ) :
    rho * (4 * ‖covector i k p hp rho D‖ ^ 2) =
      (D ((LocalConformalFrame.coordinates i k p hp).symm 1)) ^ 2 +
      (D ((LocalConformalFrame.coordinates i k p hp).symm Complex.I)) ^ 2 := by
  rw [covector_norm_sq]
  simp only [LocalConformalFrame.frame, map_smul, smul_eq_mul,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : rho * (1/Real.sqrt rho) ^ 2 = 1 := by
    field_simp
    exact (Real.sq_sqrt hr.le).symm
  calc
    _ = (rho * (1/Real.sqrt rho)^2) *
        ((D ((LocalConformalFrame.coordinates i k p hp).symm 1))^2 +
          (D ((LocalConformalFrame.coordinates i k p hp).symm Complex.I))^2) := by ring
    _ = _ := by rw [hs, one_mul]

theorem localGradient_energy (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (rho : ℝ) (hr : 0 < rho) (D : TangentSpace Ic p →L[ℝ] ℝ) :
    LocalConformalFrame.metric i k p hp rho (localGradient i k p hp rho D)
      (localGradient i k p hp rho D) = 4 * ‖covector i k p hp rho D‖ ^ 2 := by
  apply (mul_left_cancel₀ (ne_of_gt hr))
  rw [covector_density i k p hp rho hr D]
  simp [LocalConformalFrame.metric_apply, localGradient, real_inner_smul_left,
    real_inner_smul_right, Complex.inner, Complex.mul_re, Complex.mul_im]
  field_simp [ne_of_gt hr]
  <;> ring

theorem localGradient_agree (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)
    (rho tau : ℝ) (hr : 0 < rho) (ht : 0 < tau)
    (hc : rho = tau * ‖multiplier i j k l p‖ ^ 2) (D : TangentSpace Ic p →L[ℝ] ℝ) :
    localGradient i k p hp rho D = localGradient j l p hq tau D := by
  apply localGradient_unique j l p hq tau ht D
  intro w
  rw [← metric_agree i j k l p hp hq rho tau hc]
  exact localGradient_pairing i k p hp rho hr D w

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : V →ₗ[ℝ] (Space → ℝ)) (hf : ∀ u, ContMDiff Ic R ω (F u))
  (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

def gradient (u : V) (p : Space) : TangentSpace Ic p :=
  C.glue (fun j q => localGradient (C.side j) (C.kind j) q.val
    (C.sub_source j (subset_closure (C.cell_subset j q.property)))
    (rho (C.side j) (C.kind j) (C.cellLift j q)) (differential F u q.val)) p

set_option backward.isDefEq.respectTransparency false in
theorem gradient_of_mem (u : V) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    gradient F C rho u p = localGradient (C.side j) (C.kind j) p
      (C.cellLift j ⟨p,hp⟩).property (rho (C.side j) (C.kind j) (C.cellLift j ⟨p,hp⟩))
      (differential F u p) := by
  unfold gradient
  exact C.glue_of_mem _ hp

variable (hc : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)

include hc hpos in
theorem gradient_in_chart (u : V) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    gradient F C rho u p = localGradient i k p hp (rho i k ⟨p,hp⟩) (differential F u p) := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [gradient_of_mem F C rho u hj]
  exact localGradient_agree (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp
    _ _ (hpos _ _ _) (hpos _ _ _) (hc _ _ _ _ _ _ _) _

include hc hpos in
theorem gradient_pairing (u : V) (p : Space) (v : TangentSpace Ic p) :
    assembledMetric C rho p (gradient F C rho u p) v = differential F u p v := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hc i k p hp, gradient_in_chart F C rho hc hpos u i k p hp]
  exact localGradient_pairing i k p hp _ (hpos _ _ _) _ v

include hc hpos in
theorem gradient_unique (u : V) (p : Space) (v : TangentSpace Ic p)
    (hv : ∀ w, assembledMetric C rho p v w = differential F u p w) :
    v = gradient F C rho u p := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [gradient_in_chart F C rho hc hpos u i k p hp]
  apply localGradient_unique i k p hp _ (hpos _ _ _) (differential F u p) v
  intro w
  rw [← assembledMetric_in_chart C rho hc i k p hp]
  exact hv w

include hf hc hpos in
theorem gradient_add (u v : V) (p : Space) :
    gradient F C rho (u+v) p = gradient F C rho u p + gradient F C rho v p := by
  symm
  apply gradient_unique F C rho hc hpos (u+v) p
  intro w
  rw [map_add, LinearMap.add_apply, gradient_pairing F C rho hc hpos u p w,
    gradient_pairing F C rho hc hpos v p w]
  have hD : differential F (u+v) p = differential F u p + differential F v p := by
    change mfderiv Ic R (F (u+v)) p = _
    rw [map_add, mfderiv_add (((hf u).mdifferentiable (by simp)) p)
      (((hf v).mdifferentiable (by simp)) p)]
    rfl
  rw [hD]
  rfl

include hc hpos in
theorem gradient_independent (D : MeasurableFrame.Cover) (u : V) (p : Space) :
    gradient F C rho u p = gradient F D rho u p := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [gradient_in_chart F C rho hc hpos u i k p hp, gradient_in_chart F D rho hc hpos u i k p hp]

include hc hpos in
theorem coefficient_norm_in_chart (u : V) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    ‖coefficient F hf C rho u p‖ = ‖covector i k p hp (rho i k ⟨p,hp⟩) (differential F u p)‖ := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [coefficient_of_mem F hf C rho u hj]
  have h := covector_change (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp
    (rho (C.side j) (C.kind j) (C.cellLift j ⟨p,hj⟩)) (rho i k ⟨p,hp⟩)
    (hpos (C.side j) (C.kind j) (C.cellLift j ⟨p,hj⟩)) (hpos i k ⟨p,hp⟩)
    (hc (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp) (differential F u p)
  rw [h, norm_mul, phase_norm (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp, one_mul]

include hc hpos in
theorem coefficient_norm_independent (D : MeasurableFrame.Cover) (u : V) (p : Space) :
    ‖coefficient F hf C rho u p‖ = ‖coefficient F hf D rho u p‖ := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [coefficient_norm_in_chart F hf C rho hc hpos u i k p hp,
    coefficient_norm_in_chart F hf D rho hc hpos u i k p hp]

def energyDensity (u : V) (p : Space) : ℝ :=
  assembledMetric C rho p (gradient F C rho u p) (gradient F C rho u p)

include hc hpos in
theorem energyDensity_eq (u : V) (p : Space) :
    energyDensity F C rho u p = 4 * ‖coefficient F hf C rho u p‖ ^ 2 := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [energyDensity, assembledMetric_in_chart C rho hc i k p hp,
    gradient_in_chart F C rho hc hpos u i k p hp,
    coefficient_norm_in_chart F hf C rho hc hpos u i k p hp]
  exact localGradient_energy i k p hp _ (hpos _ _ _) _

/-- Mixed pointwise metric pairing of actual differential-representing gradients. -/
def metricPair (u v : V) (p : Space) : ℝ :=
  assembledMetric C rho p (gradient F C rho u p) (gradient F C rho v p)

include hc hpos in
theorem metricPair_eq (u v : V) (p : Space) :
    metricPair F C rho u v p = 4 * inner ℝ (coefficient F hf C rho u p) (coefficient F hf C rho v p) := by
  have hs : assembledMetric C rho p (gradient F C rho v p) (gradient F C rho u p) =
      assembledMetric C rho p (gradient F C rho u p) (gradient F C rho v p) := by
    obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
    rw [assembledMetric_in_chart C rho hc i k p hp]
    exact LocalConformalFrame.metric_symmetric _ _ _ _ _ _ _
  have h := energyDensity_eq F hf C rho hc hpos (u+v) p
  rw [energyDensity, gradient_add F hf C rho hc hpos u v p] at h
  simp only [map_add, LinearMap.add_apply, Pi.add_apply] at h
  rw [hs, norm_add_sq_real] at h
  have hu := energyDensity_eq F hf C rho hc hpos u p
  have hv := energyDensity_eq F hf C rho hc hpos v p
  unfold energyDensity at hu hv
  unfold metricPair
  linarith

variable (vol : Measure Space) [IsFiniteMeasure vol] (hcont : ∀ i k, Continuous (rho i k))

include hf hc hpos hcont in
theorem energyDensity_integrable (u : V) : Integrable (energyDensity F C rho u) vol := by
  have h := coefficient_memLp F hf C rho hcont hpos vol u 2
  have hi := (h.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul 4
  exact hi.congr (Filter.Eventually.of_forall (fun p => (energyDensity_eq F hf C rho hc hpos u p).symm))

include hf hc hpos hcont in
theorem metricPair_integrable (u v : V) : Integrable (metricPair F C rho u v) vol := by
  have hu := coefficient_memLp F hf C rho hcont hpos vol u 2
  have hv := coefficient_memLp F hf C rho hcont hpos vol v 2
  have hi := (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).const_mul 4
  apply hi.congr
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hp hq
  rw [hp,hq]
  exact (metricPair_eq F hf C rho hc hpos u v p).symm

def referenceForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (coefficient F hf C rho)
    (fun u => coefficient_memLp F hf C rho hcont hpos vol u 2)

include hc in
theorem referenceForm_diag (u : V) :
    referenceForm F hf C rho hpos vol hcont u u = ∫ p, energyDensity F C rho u p ∂vol := by
  rw [referenceForm, NonlinearForm.integralForm_diag, GradientForm.energy, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun p => (energyDensity_eq F hf C rho hc hpos u p).symm))

include hc in
theorem referenceForm_integral (u v : V) :
    referenceForm F hf C rho hpos vol hcont u v = ∫ p, metricPair F C rho u v p ∂vol := by
  rw [referenceForm, NonlinearForm.integralForm_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun p => (metricPair_eq F hf C rho hc hpos u v p).symm))

theorem referenceForm_symmetric (u v : V) :
    referenceForm F hf C rho hpos vol hcont u v = referenceForm F hf C rho hpos vol hcont v u :=
  NonlinearForm.integralForm_symm _ _ _ _ _

include hc in
theorem referenceForm_independent (D : MeasurableFrame.Cover) (u v : V) :
    referenceForm F hf C rho hpos vol hcont u v = referenceForm F hf D rho hpos vol hcont u v := by
  have hd (w : V) : referenceForm F hf C rho hpos vol hcont w w =
      referenceForm F hf D rho hpos vol hcont w w := by
    rw [referenceForm, referenceForm, NonlinearForm.integralForm_diag, NonlinearForm.integralForm_diag,
      GradientForm.energy, GradientForm.energy]
    exact congrArg (fun f : Space → ℝ => 4 * ∫ p, f p ∂vol) (funext (fun p => by
      rw [coefficient_norm_independent F hf C rho hc hpos D w p]))
  have h := hd (u+v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [referenceForm_symmetric F hf C rho hpos vol hcont v u,
    referenceForm_symmetric F hf D rho hpos vol hcont v u] at h
  linarith [hd u,hd v]

theorem referenceForm_constant (one : V) (t : ℝ) (hone : ∀ p, F one p = t) (u : V) :
    referenceForm F hf C rho hpos vol hcont one u = 0 := by
  have hz := coefficient_constant F hf C rho one t hone
  rw [referenceForm, NonlinearForm.integralForm_apply, hz]
  simp

variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ)

/-- Full nonlinear density, using actual Borel-selected trial covectors. -/
def density (u : V) (p : Space) : ℝ :=
  NonlinearEnergy.density (BeltramiEnergy.selected C mu p) (coefficient F hf C rho u p)

include hc hpos in
theorem density_in_chart (hm : BeltramiEnergy.Compatible mu) (u : V) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    density F hf C rho mu u p = NonlinearEnergy.density (mu i k ⟨p,hp⟩)
      (covector i k p hp (rho i k ⟨p,hp⟩) (differential F u p)) := by
  obtain ⟨j,hj⟩ := C.mem_cell p
  unfold density
  rw [BeltramiEnergy.selected_of_mem C mu hj, coefficient_of_mem F hf C rho u hj]
  symm
  rw [hm (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp,
    covector_change (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp
      _ _ (hpos _ _ _) (hpos _ _ _) (hc _ _ _ _ _ _ _)]
  exact BeltramiEnergy.density_phase _ _ _ (phase_norm (C.side j) i (C.kind j) k p (C.cellLift j ⟨p,hj⟩).property hp)

include hc hpos in
theorem density_independent (hm : BeltramiEnergy.Compatible mu) (D : MeasurableFrame.Cover)
    (u : V) (p : Space) : density F hf C rho mu u p = density F hf D rho mu u p := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  rw [density_in_chart F hf C rho hc hpos mu hm u i k p hp,
    density_in_chart F hf D rho hc hpos mu hm u i k p hp]

variable (hmu : ∀ i k, Measurable (mu i k)) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hb : ∀ i l p, ‖mu i l p‖ ≤ k)

include hpos hcont hmu hk hk1 hb in
theorem density_integrable (u : V) : Integrable (density F hf C rho mu u) vol :=
  NonlinearEnergy.density_integrable hk hk1 (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable
    (Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb))
    (coefficient_memLp F hf C rho hcont hpos vol u 2)

def deformed : V →ₗ[ℝ] (Space → ℂ) :=
  NonlinearForm.deformedGradient (coefficient F hf C rho) (BeltramiEnergy.selected C mu)

include hpos hcont hmu hk hk1 hb in
theorem deformed_memLp (u : V) : MemLp (deformed F hf C rho mu u) 2 vol :=
  NonlinearForm.deformed_memLp _ (fun u => coefficient_memLp F hf C rho hcont hpos vol u 2)
    _ k hk hk1 (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable
    (Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb)) u

def form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (deformed F hf C rho mu)
    (deformed_memLp F hf C rho hpos vol hcont mu hmu k hk hk1 hb)

theorem form_diag (u : V) :
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb u u = ∫ p, density F hf C rho mu u p ∂vol := by
  rw [form, NonlinearForm.integralForm_diag]
  exact NonlinearForm.deformed_energy _ _ k hk1
    (Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb)) u

theorem form_symmetric (u v : V) :
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb u v =
      form F hf C rho hpos vol hcont mu hmu k hk hk1 hb v u :=
  NonlinearForm.integralForm_symm _ _ _ _ _

theorem form_constant (one : V) (t : ℝ) (hone : ∀ p, F one p = t) (u : V) :
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb one u = 0 := by
  have hz : deformed F hf C rho mu one = 0 := by
    funext p
    change (conj (coefficient F hf C rho one p) - BeltramiEnergy.selected C mu p *
      coefficient F hf C rho one p) / (Real.sqrt (1-‖BeltramiEnergy.selected C mu p‖^2) : ℂ) = 0
    rw [coefficient_constant F hf C rho one t hone]
    simp
  rw [form, NonlinearForm.integralForm_apply, hz]
  simp

theorem form_bounds (u : V) :
    ((1-k)/(1+k)) * referenceForm F hf C rho hpos vol hcont u u ≤
      form F hf C rho hpos vol hcont mu hmu k hk hk1 hb u u ∧
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb u u ≤
      ((1+k)/(1-k)) * referenceForm F hf C rho hpos vol hcont u u := by
  rw [form_diag, referenceForm, NonlinearForm.integralForm_diag]
  exact NonlinearEnergy.energy_bounds hk hk1 (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable
    (Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb))
    (coefficient_memLp F hf C rho hcont hpos vol u 2)

theorem form_expansion :
    let d := coefficient F hf C rho
    let hd := fun u => coefficient_memLp F hf C rho hcont hpos vol u 2
    let hm := (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable (μ := vol)
    let hb' := Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb)
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb = referenceForm F hf C rho hpos vol hcont +
      GradientForm.l2Form vol d hd (BeltramiEnergy.selected C mu) k hm hb' +
      HigherEnergy.quadratic vol d hd (BeltramiEnergy.selected C mu) k hk hm hb' +
      HigherEnergy.cubic vol d hd (BeltramiEnergy.selected C mu) k hk hm hb' +
      HigherEnergy.quartic vol d hd (BeltramiEnergy.selected C mu) k hk hk1 hm hb' :=
  HigherEnergy.form_decomposition vol _ _ (BeltramiEnergy.selected C mu) k hk hk1
    (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable
    (Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb))

include hc in
theorem form_independent (hm : BeltramiEnergy.Compatible mu) (D : MeasurableFrame.Cover) (u v : V) :
    form F hf C rho hpos vol hcont mu hmu k hk hk1 hb u v =
      form F hf D rho hpos vol hcont mu hmu k hk hk1 hb u v := by
  have hd (w : V) : form F hf C rho hpos vol hcont mu hmu k hk hk1 hb w w =
      form F hf D rho hpos vol hcont mu hmu k hk hk1 hb w w := by
    rw [form_diag, form_diag]
    exact integral_congr_ae (Filter.Eventually.of_forall (density_independent F hf C rho hc hpos mu hm D w))
  have h := hd (u+v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [form_symmetric F hf C rho hpos vol hcont mu hmu k hk hk1 hb v u,
    form_symmetric F hf D rho hpos vol hcont mu hmu k hk hk1 hb v u] at h
  linarith [hd u,hd v]

end Bolza.SmoothEnergy
