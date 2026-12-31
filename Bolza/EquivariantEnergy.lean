/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SmoothEnergy

@[expose] public section
noncomputable section
namespace Bolza.EquivariantEnergy
open Complex Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open GluedCurve CurveAtlas
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Constants and the full scalar span of the three actual cyclic components.
No complete H1 norm, physical eigenbasis or normalization is imposed. -/
abbrev Coefficients := ℝ × Octahedral.Triple

variable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c d : J → Fin 2)

def values : Coefficients →ₗ[ℝ] (Space → ℝ) where
  toFun u p := u.1 + ∑ n : Fin 3, u.2 n * EquivariantTrial.trial s coef a b c d p n
  map_add' u v := by
    ext p
    change (u.1 + v.1) + (∑ n : Fin 3, (u.2 n + v.2 n) * EquivariantTrial.trial s coef a b c d p n) =
      (u.1 + ∑ n : Fin 3, u.2 n * EquivariantTrial.trial s coef a b c d p n) +
      (v.1 + ∑ n : Fin 3, v.2 n * EquivariantTrial.trial s coef a b c d p n)
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r u := by
    ext p
    change r * u.1 + (∑ n : Fin 3, (r * u.2 n) * EquivariantTrial.trial s coef a b c d p n) =
      r * (u.1 + ∑ n : Fin 3, u.2 n * EquivariantTrial.trial s coef a b c d p n)
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]

theorem values_continuous (u : Coefficients) : Continuous (values s coef a b c d u) :=
  continuous_const.add (continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (EquivariantTrial.continuous_trial s coef a b c d n)))

theorem values_in_charts (u : Coefficients) (i : Bool) (k : Kind) (z : ℂ)
    (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => values s coef a b c d u ((chart i k).symm w)) z := by
  exact contDiffAt_const.add (ContDiffAt.sum (fun n _ => contDiffAt_const.mul
    (EquivariantRegularity.trial_in_charts s coef a b c d n i k z hz)))

theorem smooth_values (u : Coefficients) : ContMDiff Ic R ω (values s coef a b c d u) := by
  apply contMDiff_iff.mpr
  refine ⟨values_continuous s coef a b c d u, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i,k,he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => values s coef a b c d u ((chart i k).symm w)) (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact (values_in_charts s coef a b c d u i k z hz).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

def one : Coefficients := (1,0)
def column (n : Fin 3) : Coefficients := (0,Pi.single n 1)

theorem one_value (p : Space) : values s coef a b c d one p = 1 := by simp [values,one]

theorem column_value (n : Fin 3) (p : Space) :
    values s coef a b c d (column n) p = EquivariantTrial.trial s coef a b c d p n := by
  simp [values,column,Pi.single_apply]

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hpos : ∀ i k p, 0 < rho i k p) (vol : Measure Space) [IsFiniteMeasure vol]
  (hcont : ∀ i k, Continuous (rho i k))

/-- Exact actual Borel-frame covectors of the full literal scalar trial span. -/
def coefficient : Coefficients →ₗ[ℝ] (Space → ℂ) :=
  SmoothFrame.coefficient (values s coef a b c d) (smooth_values s coef a b c d) C rho

include hpos hcont in
theorem coefficient_memLp (u : Coefficients) (q : ℝ≥0∞) : MemLp (coefficient s coef a b c d C rho u) q vol :=
  SmoothFrame.coefficient_memLp (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hcont hpos vol u q

def referenceForm : Coefficients →ₗ[ℝ] Coefficients →ₗ[ℝ] ℝ :=
  SmoothEnergy.referenceForm (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hpos vol hcont

theorem reference_constant (u : Coefficients) :
    referenceForm s coef a b c d C rho hpos vol hcont one u = 0 :=
  SmoothEnergy.referenceForm_constant (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hpos vol hcont one 1 (one_value s coef a b c d) u

/-- Actual L2 mass on the same constant-adjoined scalar trial space. -/
def massForm : Coefficients →ₗ[ℝ] Coefficients →ₗ[ℝ] ℝ :=
  MassWeak.mass vol (values s coef a b c d) (fun u => by
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact ContinuousMap.memLp (p := 2) (μ := vol) ℝ ⟨_, values_continuous s coef a b c d u⟩)

theorem reference_center (u : Coefficients) :
    referenceForm s coef a b c d C rho hpos vol hcont
      (SchurMass.center (massForm s coef a b c d vol) one u)
      (SchurMass.center (massForm s coef a b c d vol) one u) =
    referenceForm s coef a b c d C rho hpos vol hcont u u :=
  SchurMass.energy_center _ _ one
    (SmoothEnergy.referenceForm_symmetric (values s coef a b c d) (smooth_values s coef a b c d)
      C rho hpos vol hcont)
    (reference_constant s coef a b c d C rho hpos vol hcont) u

variable (hc : FrameChange.Compatible rho)

include hc in
theorem intrinsic_diagonal (u : Coefficients) :
    referenceForm s coef a b c d C rho hpos vol hcont u u =
      ∫ p, FrameChange.assembledMetric C rho p
        (SmoothEnergy.gradient (values s coef a b c d) C rho u p)
        (SmoothEnergy.gradient (values s coef a b c d) C rho u p) ∂vol :=
  SmoothEnergy.referenceForm_diag (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hc hpos vol hcont u

include hc in
theorem intrinsic_pair (u v : Coefficients) :
    referenceForm s coef a b c d C rho hpos vol hcont u v =
      ∫ p, FrameChange.assembledMetric C rho p
        (SmoothEnergy.gradient (values s coef a b c d) C rho u p)
        (SmoothEnergy.gradient (values s coef a b c d) C rho v p) ∂vol :=
  SmoothEnergy.referenceForm_integral (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hc hpos vol hcont u v

include hc in
theorem reference_independent (D : MeasurableFrame.Cover) (u v : Coefficients) :
    referenceForm s coef a b c d C rho hpos vol hcont u v =
      referenceForm s coef a b c d D rho hpos vol hcont u v :=
  SmoothEnergy.referenceForm_independent (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hc hpos vol hcont D u v

variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) (hmu : ∀ i k, Measurable (mu i k))
  (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ i l p, ‖mu i l p‖ ≤ k)

def form : Coefficients →ₗ[ℝ] Coefficients →ₗ[ℝ] ℝ :=
  SmoothEnergy.form (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hpos vol hcont mu hmu k hk hk1 hb

include hc in
theorem form_independent (hm : BeltramiEnergy.Compatible mu) (D : MeasurableFrame.Cover)
    (u v : Coefficients) :
    form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb u v =
      form s coef a b c d D rho hpos vol hcont mu hmu k hk hk1 hb u v :=
  SmoothEnergy.form_independent (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hc hpos vol hcont mu hmu k hk hk1 hb hm D u v

theorem form_bounds (u : Coefficients) :
    ((1-k)/(1+k)) * referenceForm s coef a b c d C rho hpos vol hcont u u ≤
      form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb u u ∧
    form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb u u ≤
      ((1+k)/(1-k)) * referenceForm s coef a b c d C rho hpos vol hcont u u :=
  SmoothEnergy.form_bounds (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hpos vol hcont mu hmu k hk hk1 hb u

/-- Constant subtraction by the actual L2 mass preserves full nonlinear energy. -/
theorem form_center (u : Coefficients) :
    form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb
      (SchurMass.center (massForm s coef a b c d vol) one u)
      (SchurMass.center (massForm s coef a b c d vol) one u) =
    form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb u u :=
  SchurMass.energy_center _ _ one
    (SmoothEnergy.form_symmetric (values s coef a b c d) (smooth_values s coef a b c d)
      C rho hpos vol hcont mu hmu k hk hk1 hb)
    (SmoothEnergy.form_constant (values s coef a b c d) (smooth_values s coef a b c d)
      C rho hpos vol hcont mu hmu k hk hk1 hb one 1 (one_value s coef a b c d)) u

/-- Exact signed expansion on the full actual cyclic scalar span, including mixed pairs. -/
theorem form_expansion :
    let g := coefficient s coef a b c d C rho
    let hg := fun u => coefficient_memLp s coef a b c d C rho hpos vol hcont u 2
    let hm := (BeltramiEnergy.selected_measurable C mu hmu).aestronglyMeasurable (μ := vol)
    let hb' := Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb)
    form s coef a b c d C rho hpos vol hcont mu hmu k hk hk1 hb =
      referenceForm s coef a b c d C rho hpos vol hcont +
      GradientForm.l2Form vol g hg (BeltramiEnergy.selected C mu) k hm hb' +
      HigherEnergy.quadratic vol g hg (BeltramiEnergy.selected C mu) k hk hm hb' +
      HigherEnergy.cubic vol g hg (BeltramiEnergy.selected C mu) k hk hm hb' +
      HigherEnergy.quartic vol g hg (BeltramiEnergy.selected C mu) k hk hk1 hm hb' :=
  SmoothEnergy.form_expansion (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hpos vol hcont mu hmu k hk hk1 hb

/-- Actual quadratic source combinations feed the literal full trial span on
its entire previously derived qualitative closed coefficient ball. -/
def sourceForm (z : Fin 3 → ℂ)
    (hz : QuadraticNorm.coefficientSize z ≤ QuadraticNorm.radius rho hc hcont hpos) :
    Coefficients →ₗ[ℝ] Coefficients →ₗ[ℝ] ℝ :=
  form s coef a b c d C rho hpos vol hcont (QuadraticNorm.mu z rho)
    (fun i k => (QuadraticNorm.mu_continuous z rho hcont hpos i k).measurable)
    (1/2) (by norm_num) (by norm_num) (QuadraticNorm.radius_bound rho hc hcont hpos z hz)

theorem sourceForm_independent (z : Fin 3 → ℂ)
    (hz : QuadraticNorm.coefficientSize z ≤ QuadraticNorm.radius rho hc hcont hpos)
    (D : MeasurableFrame.Cover) (u v : Coefficients) :
    sourceForm s coef a b c d C rho hpos vol hcont hc z hz u v =
      sourceForm s coef a b c d D rho hpos vol hcont hc z hz u v :=
  SmoothEnergy.form_independent (values s coef a b c d) (smooth_values s coef a b c d)
    C rho hc hpos vol hcont (QuadraticNorm.mu z rho)
    (fun i k => (QuadraticNorm.mu_continuous z rho hcont hpos i k).measurable)
    (1/2) (by norm_num) (by norm_num) (QuadraticNorm.radius_bound rho hc hcont hpos z hz)
    (QuadraticNorm.mu_compatible z rho hc hpos) D u v

theorem sourceForm_bounds (z : Fin 3 → ℂ)
    (hz : QuadraticNorm.coefficientSize z ≤ QuadraticNorm.radius rho hc hcont hpos) (u : Coefficients) :
    (1/3) * referenceForm s coef a b c d C rho hpos vol hcont u u ≤
      sourceForm s coef a b c d C rho hpos vol hcont hc z hz u u ∧
    sourceForm s coef a b c d C rho hpos vol hcont hc z hz u u ≤
      3 * referenceForm s coef a b c d C rho hpos vol hcont u u := by
  have h := form_bounds s coef a b c d C rho hpos vol hcont (QuadraticNorm.mu z rho)
    (fun i k => (QuadraticNorm.mu_continuous z rho hcont hpos i k).measurable)
    (1/2) (by norm_num) (by norm_num) (QuadraticNorm.radius_bound rho hc hcont hpos z hz) u
  norm_num at h
  exact h

/-- A genuine literal axial-factor trial and the actual constant column. -/
theorem model :
    let s := (Finset.univ : Finset (Fin 1));
    let f := values s (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2));
    f one infinity = 1 ∧ f (column 0) infinity = 0 ∧
      ∃ p : Affine, p.val.1 = 4 ∧ f (column 0) (inclusion false p) = -120 / 289 := by
  dsimp only
  constructor
  · exact one_value _ _ _ _ _ _ _
  · simp only [column_value]
    exact EquivariantRegularity.actual_branch_trial_model

end Bolza.EquivariantEnergy
