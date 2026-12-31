/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.GeneratorTransport
public import Bolza.IntegralCoefficientRadius

@[expose] public section
noncomputable section
namespace Bolza.SourceHermitian
open Complex MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
open GluedCurve GeneratorTransport

variable (C : MeasurableFrame.Cover)
  (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
  (hpos : ∀ i k p, 0 < rho i k p)
  (vol : Measure Space) [IsFiniteMeasure vol]

/-- The imaginary part of the actual complex source-product integral. -/
def imagPair (n m : Fin 3) : ℝ :=
  ∫ p, (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im ∂vol

include hr hcont hpos in
theorem imagPair_integrable (n m : Fin 3) :
    Integrable (fun p => (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im) vol := by
  have hn := sourceSelected_memLp C rho hr hcont hpos vol n 2
  have hm := (sourceSelected_memLp C rho hr hcont hpos vol m 2).const_mul I
  have hi := L2.integrable_inner (𝕜 := ℝ) (hn.toLp _) (hm.toLp _)
  apply hi.congr
  filter_upwards [hn.coeFn_toLp, hm.coeFn_toLp] with p hp hq
  rw [hp,hq]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im]
  <;> ring

include hr hpos in
theorem imagPair_action (g : Generator) (hg : g.DensityInvariant rho)
    (hv : MeasurePreserving g.homeomorph vol vol) (n m : Fin 3) :
    imagPair C rho vol n m = g.sign n * g.sign m * imagPair C rho vol (g.index n) (g.index m) := by
  unfold imagPair
  have hv' : MeasurePreserving g.homeomorph.toMeasurableEquiv vol vol := hv
  rw [← hv'.integral_comp' (fun p => (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im)]
  calc
    _ = ∫ p, (g.sign n * g.sign m) *
        (sourceSelected C rho (g.index n) p * conj (sourceSelected C rho (g.index m) p)).im ∂vol := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        change (sourceSelected C rho n (g.homeomorph p) * conj (sourceSelected C rho m (g.homeomorph p))).im = _
        rw [g.selected_pair C rho hr hpos hg n m p]
        simp [Complex.mul_im])
    _ = _ := integral_const_mul _ _

theorem imagPair_diag (n : Fin 3) : imagPair C rho vol n n = 0 := by
  unfold imagPair
  have he (p : Space) : (sourceSelected C rho n p * conj (sourceSelected C rho n p)).im = 0 := by
    simp [Complex.mul_im]
    ring
  simp_rw [he]
  simp

variable (hg : ∀ g : Generator, g.DensityInvariant rho)
  (hv : ∀ g : Generator, MeasurePreserving g.homeomorph vol vol)

include hr hpos hg hv in
theorem imagPair_zero (n m : Fin 3) : imagPair C rho vol n m = 0 := by
  have hx := imagPair_action C rho hr hpos vol .reciprocal (hg .reciprocal) (hv .reciprocal) n m
  have hz := imagPair_action C rho hr hpos vol .negation (hg .negation) (hv .negation) n m
  by_cases he : n = m
  · subst m; exact imagPair_diag C rho vol n
  · fin_cases n <;> fin_cases m
    all_goals norm_num [Generator.sign, Generator.index, Octahedral.charX, Octahedral.charZ] at hx hz
    all_goals norm_num at he
    all_goals norm_num
    all_goals linarith

/-- The source scale is an actual integral; it is not assigned a physical WP value. -/
def weight : ℝ := FormPullback.wp vol (sourceSelected C rho 0) (sourceSelected C rho 0)

include hr hpos hg hv in
theorem realPair_entry (n m : Fin 3) :
    FormPullback.wp vol (sourceSelected C rho n) (sourceSelected C rho m) =
      if n = m then weight C rho vol else 0 := by
  have h := congrFun (congrFun (actual_gram_scalar C rho hr hpos hg vol hv) n) m
  simpa [FormPullback.gram, weight, Matrix.one_apply] using h

/-- A literal i source coefficient acts by -i on its normalized Beltrami field. -/
theorem selected_basis (e : Fin 3 × Fin 2) :
    QuadraticGram.selectedMap C rho (QuadraticGram.basisCoefficient e) =
      fun p => (if e.2 = 0 then 1 else -I) * sourceSelected C rho e.1 p := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  change BeltramiEnergy.selected C (QuadraticNorm.mu (QuadraticGram.basisCoefficient e) rho) p = _
  rw [sourceSelected, BeltramiEnergy.selected_of_mem C _ hj, BeltramiEnergy.selected_of_mem C _ hj]
  simp only [QuadraticNorm.mu, QuadraticGram.basisCoefficient, QuadraticNorm.combination_single,
    map_mul, QuadraticDifferential.beltrami]
  rcases e with ⟨n,a⟩
  fin_cases a <;> simp [div_eq_mul_inv] <;> ring

/- Full six-real-column Gram of the actual L2 source embedding. -/
include hr hcont hpos hg hv in
theorem six_gram_scalar :
    QuadraticGram.gram C rho hr hcont hpos vol =
      weight C rho vol • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) := by
  classical
  ext e f
  rw [QuadraticGram.gram_wp, selected_basis, selected_basis]
  rcases e with ⟨n,a⟩
  rcases f with ⟨m,b⟩
  have hre := realPair_entry C rho hr hpos vol hg hv n m
  have him := imagPair_zero C rho hr hpos vol hg hv n m
  fin_cases a <;> fin_cases b
  all_goals simp [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  · simpa [FormPullback.wp] using hre
  · have he (p : Space) :
        (sourceSelected C rho n p * conj (-(I * sourceSelected C rho m p))).re =
          -(sourceSelected C rho n p * conj (sourceSelected C rho m p)).im := by
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring
    simp only [FormPullback.wp, one_mul, he, integral_neg]
    rw [show (∫ p, (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im ∂vol) = 0 from him]
    simp
  · have he (p : Space) :
        ((-(I * sourceSelected C rho n p)) * conj (sourceSelected C rho m p)).re =
          (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im := by
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring
    simp only [FormPullback.wp, one_mul, he]
    rw [show (∫ p, (sourceSelected C rho n p * conj (sourceSelected C rho m p)).im ∂vol) = 0 from him]
  · have he (p : Space) :
        ((-(I * sourceSelected C rho n p)) * conj (-(I * sourceSelected C rho m p))).re =
          (sourceSelected C rho n p * conj (sourceSelected C rho m p)).re := by
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring
    simpa only [FormPullback.wp, he] using hre

include hr hcont hpos in
theorem weight_positive [Measure.IsOpenPosMeasure vol] : 0 < weight C rho vol :=
  actual_gram_scalar_positive C rho hr hcont hpos vol

/-- Explicit six-real coordinates, distinct from the native Pi sup norm. -/
def realCoordinate (z : Fin 3 → ℂ) (e : Fin 3 × Fin 2) : ℝ :=
  if e.2 = 0 then (z e.1).re else (z e.1).im

theorem coefficient_expansion (z : Fin 3 → ℂ) :
    (∑ e : Fin 3 × Fin 2, realCoordinate z e • QuadraticGram.basisCoefficient e) = z := by
  rw [QuadraticGram.real_expansion]
  simpa [realCoordinate] using QuadraticNorm.realCoefficients_recover z

include hr hcont hpos hg hv in
theorem coefficientForm_formula (z w : Fin 3 → ℂ) :
    QuadraticGram.coefficientForm C rho hr hcont hpos vol z w =
      weight C rho vol * ∑ n : Fin 3, (z n * conj (w n)).re := by
  classical
  have hb (e f : Fin 3 × Fin 2) :
      QuadraticGram.coefficientForm C rho hr hcont hpos vol
        (QuadraticGram.basisCoefficient e) (QuadraticGram.basisCoefficient f) =
        if e = f then weight C rho vol else 0 := by
    rw [← QuadraticGram.gram_entry, six_gram_scalar C rho hr hcont hpos vol hg hv]
    simp [Matrix.one_apply]
  have hexp : QuadraticGram.coefficientForm C rho hr hcont hpos vol z w =
      weight C rho vol * ∑ e : Fin 3 × Fin 2, realCoordinate z e * realCoordinate w e := by
    conv_lhs => rw [← coefficient_expansion z, ← coefficient_expansion w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp [hb, mul_ite, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]
  rw [hexp]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  simp [Fin.sum_univ_two, realCoordinate, Complex.mul_re]

include hr hcont hpos hg hv in
theorem coefficientForm_diagonal (z : Fin 3 → ℂ) :
    QuadraticGram.coefficientForm C rho hr hcont hpos vol z z =
      weight C rho vol * ∑ n : Fin 3, ‖z n‖ ^ 2 := by
  rw [coefficientForm_formula C rho hr hcont hpos vol hg hv]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]

include hr hcont hpos hg hv in
theorem integralNorm_square (z : Fin 3 → ℂ) :
    IntegralCoefficientRadius.integralNorm C rho hr hcont hpos vol z ^ 2 =
      weight C rho vol * ∑ n : Fin 3, ‖z n‖ ^ 2 := by
  rw [IntegralCoefficientRadius.integralNorm_eq_L2]
  have hd : QuadraticGram.coefficientForm C rho hr hcont hpos vol z z =
      ‖QuadraticGram.embedding C rho hr hcont hpos vol z‖ ^ 2 := by
    change (1 / 4 : ℝ) * (4 * inner ℝ (QuadraticGram.embedding C rho hr hcont hpos vol z)
      (QuadraticGram.embedding C rho hr hcont hpos vol z)) = _
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [← hd, coefficientForm_diagonal C rho hr hcont hpos vol hg hv]

/- A genuine mixed real/imaginary source direction tests the common scale. -/
include hr hcont hpos hg hv in
theorem mixed_direction_model [Measure.IsOpenPosMeasure vol] :
    QuadraticGram.coefficientForm C rho hr hcont hpos vol (Pi.single 0 (1 + I)) (Pi.single 0 (1 + I)) =
      2 * weight C rho vol ∧
    0 < QuadraticGram.coefficientForm C rho hr hcont hpos vol (Pi.single 0 (1 + I)) (Pi.single 0 (1 + I)) := by
  have h : QuadraticGram.coefficientForm C rho hr hcont hpos vol (Pi.single 0 (1 + I)) (Pi.single 0 (1 + I)) =
      2 * weight C rho vol := by
    rw [coefficientForm_formula C rho hr hcont hpos vol hg hv]
    norm_num [Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
    ring
  exact ⟨h, h.symm ▸ mul_pos (by norm_num) (weight_positive C rho hr hcont hpos vol)⟩

end Bolza.SourceHermitian
