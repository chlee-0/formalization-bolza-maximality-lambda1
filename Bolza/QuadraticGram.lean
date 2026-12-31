/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.QuadraticNorm
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section
noncomputable section
namespace Bolza.QuadraticGram
open Complex Topology MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open GluedCurve CurveAtlas QuadraticDifferential QuadraticNorm

/-- The actual point of the curve represented by an admissible parameter. -/
def parameterPoint (i : Bool) (k : Kind) (w : ℂ) (hw : w ∈ parameters k) : FrameRegularity.Patch i k :=
  ⟨(chart i k).symm w, (chart i k).map_target (by rw [chart_target]; exact hw)⟩

theorem combination_at_parameter (z : Fin 3 → ℂ) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w ∈ parameters k) :
    combination z i k (parameterPoint i k w hw) = parameterCombination z i k w := by
  rw [combination_in_chart]
  change parameterCombination z i k (chart i k ((chart i k).symm w)) = _
  rw [(chart i k).right_inv (by rw [chart_target]; exact hw)]

theorem parameterPoint_infinity :
    (parameterPoint true .zero 0 BranchChart.zero_in_domain).val = infinity := by
  change (chart true .zero).symm 0 = _
  rw [← infinity_coordinate]
  exact (chart true .zero).left_inv infinity_chart

theorem source_origin (n : Fin 3) :
    sourceCoefficient n false .zero 0 = ![-4, -4 * I, 0] n := by
  have hq (j : Fin 3) : coefficient j false .zero 0 = if j = 0 then -4 else 0 := by
    rw [coefficient_zero j 0 BranchChart.zero_in_domain]
    fin_cases j <;> norm_num [BranchChart.unitRoot_zero]
  fin_cases n <;> simp [sourceCoefficient, hq] <;> ring

theorem source_infinity (n : Fin 3) :
    sourceCoefficient n true .zero 0 = ![-4, 4 * I, 0] n := by
  have hq (j : Fin 3) : coefficient j true .zero 0 = if j = 2 then 4 else 0 := by
    rw [coefficient_infinity j 0 BranchChart.zero_in_domain]
    fin_cases j <;> norm_num [BranchChart.unitRoot_zero]
  fin_cases n <;> simp [sourceCoefficient, hq] <;> ring

theorem source_quarter : sourceCoefficient 2 false .zero (1 / 2) =
    -2 / BranchChart.unitRoot (1 / 4) ^ 2 := by
  change 2 * coefficient 1 false .zero (1 / 2) = _
  rw [coefficient_zero 1 (1 / 2) BranchChart.nonzero_model.1]
  norm_num
  ring

theorem source_quarter_ne_zero : sourceCoefficient 2 false .zero (1 / 2) ≠ 0 := by
  rw [source_quarter]
  exact div_ne_zero (by norm_num) (pow_ne_zero _ (BranchChart.unitRoot_nonzero _))

/-- True independence of the constructed complex source fields is derived
by three actual curve-point evaluations, without a span/completeness claim. -/
theorem combination_zero (z : Fin 3 → ℂ)
    (hz : ∀ i k (p : FrameRegularity.Patch i k), combination z i k p = 0) : z = 0 := by
  have h0 := (combination_at_parameter z false .zero 0 BranchChart.zero_in_domain).symm.trans
    (hz false .zero (parameterPoint false .zero 0 BranchChart.zero_in_domain))
  have hi := (combination_at_parameter z true .zero 0 BranchChart.zero_in_domain).symm.trans
    (hz true .zero (parameterPoint true .zero 0 BranchChart.zero_in_domain))
  simp only [parameterCombination, source_origin, Fin.sum_univ_succ] at h0
  simp only [parameterCombination, source_infinity, Fin.sum_univ_succ] at hi
  norm_num at h0 hi
  have hz0 : z 0 = 0 := by linear_combination -(h0 + hi) / 8
  have hz1 : z 1 = 0 := by
    have h : I * z 1 = 0 := by linear_combination (hi - h0) / 8
    exact (mul_eq_zero.mp h).resolve_left I_ne_zero
  have hq := (combination_at_parameter z false .zero (1 / 2) BranchChart.nonzero_model.1).symm.trans
    (hz false .zero (parameterPoint false .zero (1 / 2) BranchChart.nonzero_model.1))
  simp [parameterCombination, Fin.sum_univ_succ, hz0, hz1] at hq
  have hz2 : z 2 = 0 := hq.resolve_right (by simpa only [one_div] using source_quarter_ne_zero)
  funext n
  fin_cases n <;> assumption

/-- The actual family of analytic source coefficients across all chart sources. -/
def sourceFamily (n : Fin 3) : ∀ i k, FrameRegularity.Patch i k → ℂ :=
  fun i k p => sourceField n i k p

theorem source_linearIndependent : LinearIndependent ℂ sourceFamily := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz n
  have he : z = 0 := by
    apply combination_zero z
    intro i k p
    have h := congrFun (congrFun (congrFun hz i) k) p
    simpa only [combination, sourceFamily, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  exact congrFun he n

variable (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
  (hpos : ∀ i k p, 0 < rho i k p)

include hr hpos in
theorem pointNorm_zero_iff (z : Fin 3 → ℂ) :
    (∀ p : Space, pointNorm C rho z p = 0) ↔ z = 0 := by
  constructor
  · intro h
    apply combination_zero z
    intro i k p
    have hp := h p.val
    rw [pointNorm_in_chart C rho hr hpos z i k p.val p.property] at hp
    exact norm_eq_zero.mp ((div_eq_zero_iff.mp hp).resolve_right (ne_of_gt (hpos i k p)))
  · intro h
    subst z
    intro p
    obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
    rw [pointNorm_in_chart C rho hr hpos _ i k p hp]
    simp [combination]

/-- Actual selected source coefficients, with real linearity rather than an
incorrect complex-linearity claim for the conjugated Beltrami action. -/
def selectedMap : (Fin 3 → ℂ) →ₗ[ℝ] (Space → ℂ) where
  toFun z := BeltramiEnergy.selected C (mu z rho)
  map_add' z w := by
    funext p
    obtain ⟨j, hj⟩ := C.mem_cell p
    simp only [BeltramiEnergy.selected_of_mem C _ hj, Pi.add_apply]
    exact mu_add z w rho _ _ _
  map_smul' r z := by
    funext p
    obtain ⟨j, hj⟩ := C.mem_cell p
    simp only [BeltramiEnergy.selected_of_mem C _ hj, Pi.smul_apply]
    change mu (fun n => (r : ℂ) * z n) rho _ _ _ = (r : ℂ) * mu z rho _ _ _
    rw [mu_mul, Complex.conj_ofReal]

include hr hcont hpos in
theorem selected_memLp_all (vol : Measure Space) [IsFiniteMeasure vol]
    (z : Fin 3 → ℂ) (q : ℝ≥0∞) : MemLp (selectedMap C rho z) q vol := by
  obtain ⟨B, _, hb⟩ := exists_basis_bound rho hr hcont hpos
  exact BeltramiEnergy.selected_memLp C (mu z rho) vol
    (fun i k => (mu_continuous z rho hcont hpos i k).measurable)
    (B * coefficientSize z) (combination_bound rho B hb z) q

variable (vol : Measure Space) [IsFiniteMeasure vol]

def coefficientForm : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] ℝ :=
  (1 / 4 : ℝ) • NonlinearForm.integralForm vol (selectedMap C rho)
    (fun z => selected_memLp_all C rho hr hcont hpos vol z 2)

theorem coefficientForm_apply (z w : Fin 3 → ℂ) :
    coefficientForm C rho hr hcont hpos vol z w =
      FormPullback.wp vol (selectedMap C rho z) (selectedMap C rho w) := by
  change (1 / 4 : ℝ) * NonlinearForm.integralForm vol (selectedMap C rho) _ z w = _
  rw [NonlinearForm.integralForm_apply]
  have he (p : Space) :
      inner ℝ (selectedMap C rho z p) (selectedMap C rho w p) =
        (selectedMap C rho z p * conj (selectedMap C rho w p)).re := by
    rw [complex_inner]
    simp [Complex.mul_re]
    <;> ring
  rw [integral_congr_ae (Filter.Eventually.of_forall he)]
  unfold FormPullback.wp
  ring

theorem coefficientForm_diag (z : Fin 3 → ℂ) :
    coefficientForm C rho hr hcont hpos vol z z = ∫ p, pointNorm C rho z p ^ 2 ∂vol := by
  change (1 / 4 : ℝ) * NonlinearForm.integralForm vol (selectedMap C rho) _ z z = _
  rw [NonlinearForm.integralForm_diag, GradientForm.energy]
  change (1 / 4 : ℝ) * (4 * ∫ p, pointNorm C rho z p ^ 2 ∂vol) = _
  ring

theorem coefficientForm_symmetric (z w : Fin 3 → ℂ) :
    coefficientForm C rho hr hcont hpos vol z w = coefficientForm C rho hr hcont hpos vol w z := by
  change (1 / 4 : ℝ) * NonlinearForm.integralForm vol (selectedMap C rho) _ z w =
    (1 / 4 : ℝ) * NonlinearForm.integralForm vol (selectedMap C rho) _ w z
  rw [NonlinearForm.integralForm_symm]

theorem coefficientForm_independent (D : MeasurableFrame.Cover) (z w : Fin 3 → ℂ) :
    coefficientForm C rho hr hcont hpos vol z w = coefficientForm D rho hr hcont hpos vol z w := by
  have hd (u : Fin 3 → ℂ) : coefficientForm C rho hr hcont hpos vol u u =
      coefficientForm D rho hr hcont hpos vol u u := by
    rw [coefficientForm_diag, coefficientForm_diag]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun p =>
      congrArg (fun t : ℝ => t ^ 2) (pointNorm_independent C D rho hr hpos u p)))
  have h := hd (z + w)
  simp only [map_add, LinearMap.add_apply] at h
  rw [coefficientForm_symmetric C rho hr hcont hpos vol w z,
    coefficientForm_symmetric D rho hr hcont hpos vol w z] at h
  linarith [hd z, hd w]

include hr hcont hpos in
theorem pointNorm_sq_integrable (z : Fin 3 → ℂ) :
    Integrable (fun p => pointNorm C rho z p ^ 2) vol := by
  have h := selected_memLp_all C rho hr hcont hpos vol z 2
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

variable [Measure.IsOpenPosMeasure vol]

theorem coefficientForm_zero_iff (z : Fin 3 → ℂ) :
    coefficientForm C rho hr hcont hpos vol z z = 0 ↔ z = 0 := by
  rw [coefficientForm_diag,
    integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (pointNorm C rho z p))
      (pointNorm_sq_integrable C rho hr hcont hpos vol z)]
  constructor
  · intro hae
    have hc : Continuous (fun p : Space => pointNorm C rho z p ^ 2) :=
      (pointNorm_continuous C rho hr hcont hpos z).pow 2
    have he := (hc.ae_eq_iff_eq (μ := vol) continuous_const).mp hae
    apply (pointNorm_zero_iff C rho hr hpos z).mp
    intro p
    have h : pointNorm C rho z p ^ 2 = 0 := congrFun he p
    exact (sq_eq_zero_iff).mp h
  · intro hz
    have he := (pointNorm_zero_iff C rho hr hpos z).mpr hz
    exact Filter.Eventually.of_forall (fun p => by simp [he p])

theorem coefficientForm_positive (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    0 < coefficientForm C rho hr hcont hpos vol z z := by
  have hn : 0 ≤ coefficientForm C rho hr hcont hpos vol z z := by
    rw [coefficientForm_diag]
    exact integral_nonneg (fun _ => sq_nonneg _)
  exact lt_of_le_of_ne hn (fun h => hz ((coefficientForm_zero_iff C rho hr hcont hpos vol z).mp h.symm))

theorem coefficientForm_separating (z : Fin 3 → ℂ)
    (hz : ∀ w, coefficientForm C rho hr hcont hpos vol z w = 0) : z = 0 :=
  (coefficientForm_zero_iff C rho hr hcont hpos vol z).mp (hz z)

def embedding : (Fin 3 → ℂ) →ₗ[ℝ] Lp ℂ 2 vol :=
  NonlinearForm.liftLp vol (selectedMap C rho) (fun z => selected_memLp_all C rho hr hcont hpos vol z 2)

theorem embedding_injective : Function.Injective (embedding C rho hr hcont hpos vol) := by
  intro z w h
  have hd : embedding C rho hr hcont hpos vol (z - w) = 0 := by rw [map_sub, h, sub_self]
  have hf : coefficientForm C rho hr hcont hpos vol (z - w) (z - w) = 0 := by
    change (1 / 4 : ℝ) * (4 * inner ℝ (embedding C rho hr hcont hpos vol (z - w))
      (embedding C rho hr hcont hpos vol (z - w))) = 0
    rw [hd]
    simp
  exact sub_eq_zero.mp ((coefficientForm_zero_iff C rho hr hcont hpos vol (z - w)).mp hf)



/-- Three complex coordinate vectors and their i multiples, indexed by six
real coordinates. This does not enumerate surface eigenvalues. -/
def basisCoefficient (e : Fin 3 × Fin 2) : Fin 3 → ℂ :=
  Pi.single e.1 (if e.2 = 0 then 1 else I)

theorem real_expansion (f : Fin 3 × Fin 2 → ℝ) :
    (∑ e : Fin 3 × Fin 2, f e • basisCoefficient e) =
      realCoefficients (fun n => f (n, 0)) (fun n => f (n, 1)) := by
  classical
  funext n
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, basisCoefficient, Pi.single_apply,
    Complex.real_smul, realCoefficients, mul_ite, Finset.sum_add_distrib]
  ring

theorem basisCoefficient_independent : LinearIndependent ℝ basisCoefficient := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf e
  rw [real_expansion] at hf
  have h := congrFun hf e.1
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rcases e with ⟨n, j⟩
  fin_cases j
  · simpa [realCoefficients, Complex.mul_re, Complex.mul_im] using hre
  · simpa [realCoefficients, Complex.mul_re, Complex.mul_im] using him

def columns (e : Fin 3 × Fin 2) : Lp ℂ 2 vol :=
  embedding C rho hr hcont hpos vol (basisCoefficient e)

theorem columns_independent : LinearIndependent ℝ (columns C rho hr hcont hpos vol) :=
  basisCoefficient_independent.map' (embedding C rho hr hcont hpos vol)
    (LinearMap.ker_eq_bot.mpr (embedding_injective C rho hr hcont hpos vol))

/-- The actual six-real-direction L2 coefficient Gram, not a surface Rayleigh matrix. -/
def gram : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.gram ℝ (columns C rho hr hcont hpos vol)

omit [Measure.IsOpenPosMeasure vol] in
theorem gram_entry (e f : Fin 3 × Fin 2) :
    gram C rho hr hcont hpos vol e f =
      coefficientForm C rho hr hcont hpos vol (basisCoefficient e) (basisCoefficient f) := by
  change inner ℝ (embedding C rho hr hcont hpos vol (basisCoefficient e))
    (embedding C rho hr hcont hpos vol (basisCoefficient f)) =
    (1 / 4 : ℝ) * (4 * inner ℝ (embedding C rho hr hcont hpos vol (basisCoefficient e))
      (embedding C rho hr hcont hpos vol (basisCoefficient f)))
  ring

omit [Measure.IsOpenPosMeasure vol] in
theorem gram_wp (e f : Fin 3 × Fin 2) :
    gram C rho hr hcont hpos vol e f = FormPullback.wp vol
      (selectedMap C rho (basisCoefficient e)) (selectedMap C rho (basisCoefficient f)) := by
  rw [gram_entry, coefficientForm_apply]

theorem gram_posDef : (gram C rho hr hcont hpos vol).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (columns_independent C rho hr hcont hpos vol)

end Bolza.QuadraticGram
