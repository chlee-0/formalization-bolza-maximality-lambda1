/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.OverlapTransport
public import Bolza.IntrinsicTrial
public import Bolza.HigherEnergy

@[expose] public section
noncomputable section
namespace Bolza.BeltramiEnergy
open Complex Topology MeasureTheory
open scoped ENNReal ComplexConjugate
open GluedCurve CurveAtlas FrameChange

/-- The coefficient law is input data; harmonicity and WP normalization are not asserted. -/
def Compatible (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) : Prop :=
  ∀ i j k l p (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source),
    mu j l ⟨p, hq⟩ = mu i k ⟨p, hp⟩ * (conj (phase i j k l p)) ^ 2

theorem phase_mu_norm (q mu : ℂ) (hq : ‖q‖ = 1) :
    ‖mu * (conj q) ^ 2‖ = ‖mu‖ := by
  simp [norm_mul, norm_pow, hq]

/-- Full density, including its denominator, is invariant under the covector phase. -/
theorem density_phase (q mu a : ℂ) (hq : ‖q‖ = 1) :
    NonlinearEnergy.density (mu * (conj q) ^ 2) (q * a) =
      NonlinearEnergy.density mu a := by
  have hu : normSq q = 1 := by rw [normSq_eq_norm_sq, hq]; norm_num
  have hp : (mu * (conj q) ^ 2 * (q * a) * (q * a)).re = (mu * a * a).re := by
    rw [mul_comm q a]
    exact congrArg Complex.re (FormPullback.phase_variation q mu a a hu)
  unfold NonlinearEnergy.density
  rw [NonlinearEnergy.norm_square, NonlinearEnergy.norm_square, phase_mu_norm q mu hq, hp]
  simp [norm_mul, hq]

variable (C : MeasurableFrame.Cover) (mu : ∀ i k, FrameRegularity.Patch i k → ℂ)

/-- Select the actual local coefficients on the derived disjoint Borel cells. -/
def selected : Space → ℂ := C.glue (fun j p => mu (C.side j) (C.kind j) (C.cellLift j p))

theorem selected_of_mem {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    selected C mu p = mu (C.side j) (C.kind j) (C.cellLift j ⟨p, hp⟩) := C.glue_of_mem _ hp

theorem selected_measurable (hm : ∀ i k, Measurable (mu i k)) :
    Measurable (selected C mu) :=
  C.glue_measurable _ (fun j => (hm _ _).comp (C.cellLift_continuous j).measurable)

theorem selected_bound (k : ℝ) (hm : ∀ i l p, ‖mu i l p‖ ≤ k) (p : Space) :
    ‖selected C mu p‖ ≤ k := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [selected_of_mem C mu hj]
  exact hm _ _ _

theorem selected_memLp (vol : Measure Space) [IsFiniteMeasure vol]
    (hm : ∀ i l, Measurable (mu i l)) (k : ℝ) (hb : ∀ i l p, ‖mu i l p‖ ≤ k)
    (q : ℝ≥0∞) : MemLp (selected C mu) q vol :=
  MemLp.of_bound (selected_measurable C mu hm).aestronglyMeasurable k
    (Filter.Eventually.of_forall (selected_bound C mu k hb))

set_option backward.isDefEq.respectTransparency false in
theorem selected_norm_in_chart (hc : Compatible mu) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : ‖selected C mu p‖ = ‖mu i k ⟨p, hp⟩‖ := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [selected_of_mem C mu hj]
  have h := hc (C.side j) i (C.kind j) k p (C.cellLift j ⟨p, hj⟩).property hp
  rw [h, phase_mu_norm _ _ (phase_norm (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p, hj⟩).property hp)]
  rfl

theorem selected_norm_independent (hc : Compatible mu) (D : MeasurableFrame.Cover) (p : Space) :
    ‖selected C mu p‖ = ‖selected D mu p‖ := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [selected_norm_in_chart C mu hc i k p hp, selected_norm_in_chart D mu hc i k p hp]

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

def density (coef : J → ℝ) (p : Space) : ℝ :=
  NonlinearEnergy.density (selected C mu p)
    (C.coefficient (selectedDensity C rho) s a b c coef p)

variable (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
  (hc : Compatible mu)

set_option backward.isDefEq.respectTransparency false in
include hr hpos hc in
theorem density_in_chart (coef : J → ℝ) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    density C mu s a b c rho coef p = NonlinearEnergy.density (mu i k ⟨p, hp⟩)
      (LocalConformalFrame.coefficient i k p hp s a b c coef (rho i k ⟨p, hp⟩)) := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  unfold density
  rw [selected_of_mem C mu hj, C.coefficient_of_mem (selectedDensity C rho) s a b c coef hj]
  symm
  rw [hc (C.side j) i (C.kind j) k p (C.cellLift j ⟨p, hj⟩).property hp,
    coefficient_change (C.side j) i (C.kind j) k p
      (C.cellLift j ⟨p, hj⟩).property hp s a b c coef _ _
      (hpos _ _ _) (hpos _ _ _) (hr _ _ _ _ _ _ _)]
  exact density_phase _ _ _ (phase_norm (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p, hj⟩).property hp)

include hr hpos hc in
theorem density_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) (p : Space) :
    density C mu s a b c rho coef p = density D mu s a b c rho coef p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [density_in_chart C mu s a b c rho hr hpos hc coef i k p hp,
    density_in_chart D mu s a b c rho hr hpos hc coef i k p hp]

variable (vol : Measure Space)

def energy (coef : J → ℝ) : ℝ := ∫ p, density C mu s a b c rho coef p ∂vol

include hr hpos hc in
theorem energy_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) :
    energy C mu s a b c rho vol coef = energy D mu s a b c rho vol coef :=
  integral_congr_ae (Filter.Eventually.of_forall
    (density_independent C mu s a b c rho hr hpos hc D coef))

variable [IsFiniteMeasure vol] (hcont : ∀ i k, Continuous (rho i k))
  (hm : ∀ i k, Measurable (mu i k)) (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
  (hb : ∀ i l p, ‖mu i l p‖ ≤ k)

include hpos hcont hm hk hk1 hb in
theorem density_integrable (coef : J → ℝ) :
    Integrable (density C mu s a b c rho coef) vol :=
  NonlinearEnergy.density_integrable hk hk1 (selected_measurable C mu hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (selected_bound C mu k hb))
    (C.coefficient_memLp (selectedDensity C rho) s a b c vol
      (fun j => hcont _ _) (fun j p => hpos _ _ p) coef 2)

def deformed : (J → ℝ) →ₗ[ℝ] (Space → ℂ) :=
  NonlinearForm.deformedGradient (C.coefficient (selectedDensity C rho) s a b c) (selected C mu)

include hpos hcont hm hk hk1 hb in
theorem deformed_memLp (coef : J → ℝ) :
    MemLp (deformed C mu s a b c rho coef) 2 vol :=
  NonlinearForm.deformed_memLp _
    (fun coef => C.coefficient_memLp (selectedDensity C rho) s a b c vol
      (fun j => hcont _ _) (fun j p => hpos _ _ p) coef 2)
    _ k hk hk1 (selected_measurable C mu hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (selected_bound C mu k hb)) coef

/-- The existing L2 bilinear construction, without imposing a Hilbert norm on coefficients. -/
def form : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (deformed C mu s a b c rho)
    (deformed_memLp C mu s a b c rho hpos vol hcont hm k hk hk1 hb)

theorem form_diag (coef : J → ℝ) :
    form C mu s a b c rho hpos vol hcont hm k hk hk1 hb coef coef =
      energy C mu s a b c rho vol coef := by
  rw [form, NonlinearForm.integralForm_diag]
  exact NonlinearForm.deformed_energy _ _ k hk1
    (Filter.Eventually.of_forall (selected_bound C mu k hb)) coef

theorem form_symmetric (u v : J → ℝ) :
    form C mu s a b c rho hpos vol hcont hm k hk hk1 hb u v =
      form C mu s a b c rho hpos vol hcont hm k hk hk1 hb v u :=
  NonlinearForm.integralForm_symm _ _ _ _ _

/-- Actual finite trial coefficients supply the existing ellipticity estimate. -/
theorem form_bounds (u : J → ℝ) :
    ((1 - k) / (1 + k)) * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u ≤
      form C mu s a b c rho hpos vol hcont hm k hk hk1 hb u u ∧
    form C mu s a b c rho hpos vol hcont hm k hk hk1 hb u u ≤
      ((1 + k) / (1 - k)) * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u := by
  rw [form_diag, IntrinsicTrial.referenceForm, NonlinearForm.integralForm_diag]
  exact NonlinearEnergy.energy_bounds hk hk1 (selected_measurable C mu hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (selected_bound C mu k hb))
    (C.coefficient_memLp (selectedDensity C rho) s a b c vol
      (fun j => hcont _ _) (fun j p => hpos _ _ p) u 2)

/-- The complete existing Q1+Q2+Q3+R4 bilinear expansion on actual trial gradients. -/
theorem form_expansion :
    let d := C.coefficient (selectedDensity C rho) s a b c
    let hd := fun u => C.coefficient_memLp (selectedDensity C rho) s a b c vol
      (fun j => hcont _ _) (fun j p => hpos _ _ p) u 2
    let hmu := (selected_measurable C mu hm).aestronglyMeasurable (μ := vol)
    let hbound := Filter.Eventually.of_forall (selected_bound C mu k hb)
    form C mu s a b c rho hpos vol hcont hm k hk hk1 hb =
      IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont +
        GradientForm.l2Form vol d hd (selected C mu) k hmu hbound +
        HigherEnergy.quadratic vol d hd (selected C mu) k hk hmu hbound +
        HigherEnergy.cubic vol d hd (selected C mu) k hk hmu hbound +
        HigherEnergy.quartic vol d hd (selected C mu) k hk hk1 hmu hbound := by
  exact HigherEnergy.form_decomposition vol _ _ (selected C mu) k hk hk1
    (selected_measurable C mu hm).aestronglyMeasurable
    (Filter.Eventually.of_forall (selected_bound C mu k hb))

include hr hc in
theorem form_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) :
    form C mu s a b c rho hpos vol hcont hm k hk hk1 hb u v =
      form D mu s a b c rho hpos vol hcont hm k hk hk1 hb u v := by
  have hd (w : J → ℝ) :
      form C mu s a b c rho hpos vol hcont hm k hk hk1 hb w w =
        form D mu s a b c rho hpos vol hcont hm k hk hk1 hb w w := by
    rw [form_diag, form_diag, energy_independent C mu s a b c rho hr hpos hc vol D w]
  have h := hd (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [form_symmetric C mu s a b c rho hpos vol hcont hm k hk hk1 hb v u,
    form_symmetric D mu s a b c rho hpos vol hcont hm k hk hk1 hb v u] at h
  linarith [hd u, hd v]

/-- A nonzero admissible Beltrami coefficient on the genuine non-real overlap.
The scalar coefficient fields are not asserted to be actual trial gradients. -/
theorem nonreal_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0)
      (p : OverlapTransport.Overlap false true (.graph A hA) (.graph B hB)),
      phase false true (.graph A hA) (.graph B hB) p.val = -I ∧
      ‖(1 / 4 : ℂ)‖ < 1 ∧
      NonlinearEnergy.density ((1 / 4 : ℂ) *
        (conj (phase false true (.graph A hA) (.graph B hB) p.val)) ^ 2)
        (phase false true (.graph A hA) (.graph B hB) p.val * 1) = 12 / 5 := by
  obtain ⟨A, B, hA, hB, p, hp, hq, _, hphase⟩ := FrameChange.nonreal_model
  refine ⟨A, B, hA, hB, ⟨p, hp, hq⟩, hphase, ?_, ?_⟩
  · norm_num [norm_div]
  · rw [density_phase _ _ _ (phase_norm _ _ _ _ _ hp hq)]
    norm_num [NonlinearEnergy.density, NonlinearEnergy.norm_square, norm_div]

end Bolza.BeltramiEnergy
