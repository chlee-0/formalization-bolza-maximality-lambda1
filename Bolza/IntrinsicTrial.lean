/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FrameChange

@[expose] public section
noncomputable section
namespace Bolza.IntrinsicTrial
open Complex Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open GluedCurve CurveAtlas FrameChange
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)

/-- Local gradients agree from their actual differential representation and
metric agreement, rather than an assumed chart-invariant gradient. -/
theorem local_gradient_agree (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source)
    (coef : J → ℝ) (rho tau : ℝ) (hrho : 0 < rho) (htau : 0 < tau)
    (hc : rho = tau * ‖multiplier i j k l p‖ ^ 2) :
    LocalConformalFrame.gradient i k p hp s a b c coef rho =
      LocalConformalFrame.gradient j l p hq s a b c coef tau := by
  apply LocalConformalFrame.gradient_unique j l p hq s a b c coef tau htau
  intro w
  rw [← metric_agree i j k l p hp hq rho tau hc]
  exact LocalConformalFrame.gradient_pairing i k p hp s a b c coef rho hrho w

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

/-- The actual local trial gradients, selected on the derived Borel cells. -/
def gradient (coef : J → ℝ) (p : Space) : TangentSpace Ic p :=
  C.glue (fun j q => LocalConformalFrame.gradient (C.side j) (C.kind j) q.val
    (C.sub_source j (subset_closure (C.cell_subset j q.property))) s a b c coef
      (rho (C.side j) (C.kind j) (C.cellLift j q))) p

set_option backward.isDefEq.respectTransparency false in
theorem gradient_of_mem (coef : J → ℝ) {j : Fin C.n} {p : Space} (hp : p ∈ C.cell j) :
    gradient s a b c C rho coef p = LocalConformalFrame.gradient (C.side j) (C.kind j) p
      (C.cellLift j ⟨p, hp⟩).property s a b c coef
        (rho (C.side j) (C.kind j) (C.cellLift j ⟨p, hp⟩)) := by
  unfold gradient
  exact C.glue_of_mem _ hp

variable (hc : Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)

include hc hpos in
theorem gradient_in_chart (coef : J → ℝ) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    gradient s a b c C rho coef p =
      LocalConformalFrame.gradient i k p hp s a b c coef (rho i k ⟨p, hp⟩) := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [gradient_of_mem s a b c C rho coef hj]
  exact local_gradient_agree s a b c (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p, hj⟩).property hp coef _ _ (hpos _ _ _) (hpos _ _ _) (hc _ _ _ _ _ _ _)

include hc hpos in
theorem gradient_pairing (coef : J → ℝ) (p : Space) (v : TangentSpace Ic p) :
    assembledMetric C rho p (gradient s a b c C rho coef p) v =
      TrialDifferential.differential s a b c coef p v := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [assembledMetric_in_chart C rho hc i k p hp, gradient_in_chart s a b c C rho hc hpos coef i k p hp]
  exact LocalConformalFrame.gradient_pairing i k p hp s a b c coef _ (hpos _ _ _) v

include hc hpos in
theorem gradient_unique (coef : J → ℝ) (p : Space) (v : TangentSpace Ic p)
    (hv : ∀ w, assembledMetric C rho p v w = TrialDifferential.differential s a b c coef p w) :
    v = gradient s a b c C rho coef p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [gradient_in_chart s a b c C rho hc hpos coef i k p hp]
  apply LocalConformalFrame.gradient_unique i k p hp s a b c coef _ (hpos _ _ _) v
  intro w
  rw [← assembledMetric_in_chart C rho hc i k p hp]
  exact hv w

include hc hpos in
theorem gradient_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) (p : Space) :
    gradient s a b c C rho coef p = gradient s a b c D rho coef p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [gradient_in_chart s a b c C rho hc hpos coef i k p hp,
    gradient_in_chart s a b c D rho hc hpos coef i k p hp]

include hc hpos in
theorem coefficient_norm_in_chart (coef : J → ℝ) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    ‖C.coefficient (selectedDensity C rho) s a b c coef p‖ =
      ‖LocalConformalFrame.coefficient i k p hp s a b c coef (rho i k ⟨p, hp⟩)‖ := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [C.coefficient_of_mem (selectedDensity C rho) s a b c coef hj]
  exact (FrameChange.coefficient_norm (C.side j) i (C.kind j) k p
    (C.cellLift j ⟨p, hj⟩).property hp s a b c coef _ _
      (hpos _ _ _) (hpos _ _ _) (hc _ _ _ _ _ _ _)).symm

include hc hpos in
theorem coefficient_norm_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) (p : Space) :
    ‖C.coefficient (selectedDensity C rho) s a b c coef p‖ =
      ‖D.coefficient (selectedDensity D rho) s a b c coef p‖ := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [coefficient_norm_in_chart s a b c C rho hc hpos coef i k p hp,
    coefficient_norm_in_chart s a b c D rho hc hpos coef i k p hp]

/-- Classical metric energy density for the actual trial gradient. -/
def energyDensity (coef : J → ℝ) (p : Space) : ℝ :=
  assembledMetric C rho p (gradient s a b c C rho coef p) (gradient s a b c C rho coef p)

include hc hpos in
theorem energyDensity_eq (coef : J → ℝ) (p : Space) :
    energyDensity s a b c C rho coef p =
      4 * ‖C.coefficient (selectedDensity C rho) s a b c coef p‖ ^ 2 := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [energyDensity, assembledMetric_in_chart C rho hc i k p hp,
    gradient_in_chart s a b c C rho hc hpos coef i k p hp,
    coefficient_norm_in_chart s a b c C rho hc hpos coef i k p hp]
  exact LocalConformalFrame.gradient_norm_sq i k p hp s a b c coef _ (hpos _ _ _)

include hc hpos in
theorem energyDensity_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) (p : Space) :
    energyDensity s a b c C rho coef p = energyDensity s a b c D rho coef p := by
  rw [energyDensity_eq s a b c C rho hc hpos coef p,
    energyDensity_eq s a b c D rho hc hpos coef p,
    coefficient_norm_independent s a b c C rho hc hpos D coef p]

include hc hpos in
theorem energyDensity_nonneg (coef : J → ℝ) (p : Space) :
    0 ≤ energyDensity s a b c C rho coef p := by
  rw [energyDensity_eq s a b c C rho hc hpos coef p]
  positivity

variable (vol : Measure Space)

/-- Volume is specified here; it has not been identified with geometric area. -/
def energy (coef : J → ℝ) : ℝ := ∫ p, energyDensity s a b c C rho coef p ∂vol

include hc hpos in
theorem energy_eq (coef : J → ℝ) :
    energy s a b c C rho vol coef =
      GradientForm.energy vol (C.coefficient (selectedDensity C rho) s a b c coef) := by
  rw [energy, GradientForm.energy, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (energyDensity_eq s a b c C rho hc hpos coef))

include hc hpos in
theorem energy_independent (D : MeasurableFrame.Cover) (coef : J → ℝ) :
    energy s a b c C rho vol coef = energy s a b c D rho vol coef := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (energyDensity_independent s a b c C rho hc hpos D coef)

include hc hpos in
theorem energy_nonneg (coef : J → ℝ) : 0 ≤ energy s a b c C rho vol coef := by
  rw [energy_eq s a b c C rho hc hpos vol coef]
  exact GradientForm.energy_nonneg vol _

variable [IsFiniteMeasure vol] (hcont : ∀ i k, Continuous (rho i k))

include hc hpos hcont in
theorem energyDensity_integrable (coef : J → ℝ) :
    Integrable (energyDensity s a b c C rho coef) vol := by
  have h := C.coefficient_memLp (selectedDensity C rho) s a b c vol
    (fun j => hcont _ _) (fun j p => hpos _ _ p) coef 2
  have hi := (h.integrable_norm_pow (by decide : 2 ≠ 0)).const_mul 4
  exact hi.congr (Filter.Eventually.of_forall (fun p => (energyDensity_eq s a b c C rho hc hpos coef p).symm))

/-- Existing L2 pairing construction, now fed by measurable assembled fields. -/
def referenceForm : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  NonlinearForm.integralForm vol (C.coefficient (selectedDensity C rho) s a b c)
    (fun coef => C.coefficient_memLp (selectedDensity C rho) s a b c vol
      (fun j => hcont _ _) (fun j p => hpos _ _ p) coef 2)

include hc hpos hcont in
theorem referenceForm_diag (coef : J → ℝ) :
    referenceForm s a b c C rho hpos vol hcont coef coef = energy s a b c C rho vol coef := by
  rw [referenceForm, NonlinearForm.integralForm_diag, energy_eq s a b c C rho hc hpos vol coef]

theorem referenceForm_symmetric (u v : J → ℝ) :
    referenceForm s a b c C rho hpos vol hcont u v =
      referenceForm s a b c C rho hpos vol hcont v u :=
  NonlinearForm.integralForm_symm vol _ _ u v

include hc in
theorem referenceForm_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) :
    referenceForm s a b c C rho hpos vol hcont u v =
      referenceForm s a b c D rho hpos vol hcont u v := by
  have hd (w : J → ℝ) : referenceForm s a b c C rho hpos vol hcont w w =
      referenceForm s a b c D rho hpos vol hcont w w := by
    rw [referenceForm_diag s a b c C rho hc hpos vol hcont w,
      referenceForm_diag s a b c D rho hc hpos vol hcont w,
      energy_independent s a b c C rho hc hpos vol D w]
  have h := hd (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [referenceForm_symmetric s a b c C rho hpos vol hcont v u,
    referenceForm_symmetric s a b c D rho hpos vol hcont v u] at h
  linarith [hd u, hd v]

theorem referenceForm_constant (one : J → ℝ)
    (hone : ∀ p, TrialDifferential.values s a b c one p = 1) (u : J → ℝ) :
    referenceForm s a b c C rho hpos vol hcont one u = 0 := by
  have hz : C.coefficient (selectedDensity C rho) s a b c one = 0 :=
    TrialDifferential.complexDifferential_constant s a b c
      (C.field (selectedDensity C rho) 0) (C.field (selectedDensity C rho) 1) one 1 hone
  rw [referenceForm, NonlinearForm.integralForm_apply, hz]
  simp

/-- The actual constant-kernel form supplies energy preservation under the
already constructed mean subtraction, without continuous global frames. -/
theorem referenceForm_center (one : J → ℝ)
    (hone : ∀ p, TrialDifferential.values s a b c one p = 1) (u : J → ℝ) :
    let q := referenceForm s a b c C rho hpos vol hcont
    q (SchurMass.center (TrialDifferential.massForm s a b c vol) one u)
      (SchurMass.center (TrialDifferential.massForm s a b c vol) one u) = q u u := by
  exact SchurMass.energy_center _ _ one
    (referenceForm_symmetric s a b c C rho hpos vol hcont)
    (referenceForm_constant s a b c C rho hpos vol hcont one hone) u

/- Constant trial recognition kills the constructed actual gradient even
before any inter-chart density compatibility is supplied. -/
include hpos in
theorem gradient_constant (coef : J → ℝ) (t : ℝ)
    (hconst : ∀ p, TrialDifferential.values s a b c coef p = t) (p : Space) :
    gradient s a b c C rho coef p = 0 := by
  obtain ⟨j, hj⟩ := C.mem_cell p
  rw [gradient_of_mem s a b c C rho coef hj]
  symm
  apply LocalConformalFrame.gradient_unique (C.side j) (C.kind j) p
    (C.cellLift j ⟨p, hj⟩).property s a b c coef _ (hpos _ _ _) 0
  intro w
  rw [TrialDifferential.differential_constant s a b c coef t hconst p]
  simp

/-- Actual canonical cover and actual constant in the {1,beta} family. This
specified density-four example has no physical hyperbolic interpretation. -/
theorem constant_model (p : Space) :
    gradient Finset.univ (fun _ : Fin 2 => 0) (fun _ => 0) (fun j => j)
      MeasurableFrame.canonicalCover (fun _ _ _ => 4) ![1, 0] p = 0 := by
  exact gradient_constant _ _ _ _ _ _ (by intro i k q; norm_num) _ 1
    TrialDifferential.one_coefficients p

end Bolza.IntrinsicTrial
