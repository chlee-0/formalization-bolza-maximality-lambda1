/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.QuadraticDifferential

@[expose] public section
noncomputable section
namespace Bolza.QuadraticNorm
open Complex Topology MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal
open GluedCurve CurveAtlas

/-- Arbitrary complex coefficients include both real source triples. -/
def combination (z : Fin 3 → ℂ) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  ∑ n : Fin 3, z n * QuadraticDifferential.sourceField n i k p

/-- Literal analytic chart coefficient of an arbitrary source combination. -/
def parameterCombination (z : Fin 3 → ℂ) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  ∑ n : Fin 3, z n * QuadraticDifferential.sourceCoefficient n i k w

theorem parameterCombination_analytic (z : Fin 3 → ℂ) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w ∈ parameters k) : ContDiffAt ℂ ω (parameterCombination z i k) w :=
  ContDiffAt.sum (fun n _ => contDiffAt_const.mul (QuadraticDifferential.source_analytic n i k w hw))

theorem combination_in_chart (z : Fin 3 → ℂ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    combination z i k p = parameterCombination z i k (chart i k p.val) := rfl

theorem combination_single (n : Fin 3) (a : ℂ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    combination (Pi.single n a) i k p = a * QuadraticDifferential.sourceField n i k p := by
  classical
  simp [combination, Pi.single_apply]

theorem combination_add (z w : Fin 3 → ℂ) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    combination (z + w) i k p = combination z i k p + combination w i k p := by
  simp [combination, add_mul, Finset.sum_add_distrib]

theorem combination_mul (a : ℂ) (z : Fin 3 → ℂ) (i : Bool) (k : Kind)
    (p : FrameRegularity.Patch i k) :
    combination (fun n => a * z n) i k p = a * combination z i k p := by
  simp [combination, Finset.mul_sum, mul_assoc]

theorem combination_continuous (z : Fin 3 → ℂ) (i : Bool) (k : Kind) :
    Continuous (combination z i k) := by
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul
    (QuadraticDifferential.sourceField_continuous n i k))

theorem combination_law (z : Fin 3 → ℂ) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    combination z j l ⟨p, hq⟩ * FrameChange.multiplier i j k l p ^ 2 = combination z i k ⟨p, hp⟩ := by
  unfold combination
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_assoc, QuadraticDifferential.sourceField_law n i j k l p hp hq]

/-- The constructed source combination, with the specified metric convention. -/
def mu (z : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ℂ :=
  conj (combination z i k p) / (rho i k p : ℂ)

theorem mu_add (z w : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    mu (z + w) rho i k p = mu z rho i k p + mu w rho i k p := by
  rw [mu, combination_add, map_add, add_div]
  rfl

/-- Conjugation makes the Beltrami coefficient action antilinear over C. -/
theorem mu_mul (a : ℂ) (z : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    mu (fun n => a * z n) rho i k p = conj a * mu z rho i k p := by
  rw [mu, combination_mul, map_mul]
  unfold mu
  ring

theorem mu_expansion (z : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    mu z rho i k p = ∑ n : Fin 3, conj (z n) * QuadraticDifferential.beltrami n rho i k p := by
  simp only [mu, combination, map_sum, map_mul, QuadraticDifferential.beltrami, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem mu_compatible (z : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hp : ∀ i k p, 0 < rho i k p) :
    BeltramiEnergy.Compatible (mu z rho) := by
  intro i j k l p hi hj
  exact QuadraticDifferential.beltrami_algebra _ _ _ _ _
    (FrameChange.multiplier_ne_zero i j k l p hi hj) (ne_of_gt (hp j l ⟨p, hj⟩))
    (combination_law z i j k l p hi hj) (hr i j k l p hi hj)

theorem mu_continuous (z : Fin 3 → ℂ) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)
    (i : Bool) (k : Kind) : Continuous (mu z rho i k) :=
  (Complex.continuous_conj.comp (combination_continuous z i k)).div
    (Complex.continuous_ofReal.comp (hcont i k)) (fun p => by exact_mod_cast ne_of_gt (hpos i k p))

/-- The scalar norm is intrinsic although the selected complex coefficient
need not be continuous at cell boundaries. -/
def pointNorm (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (z : Fin 3 → ℂ) (p : Space) : ℝ := ‖BeltramiEnergy.selected C (mu z rho) p‖

theorem pointNorm_in_chart (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (z : Fin 3 → ℂ) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    pointNorm C rho z p = ‖combination z i k ⟨p, hp⟩‖ / rho i k ⟨p, hp⟩ := by
  rw [pointNorm, BeltramiEnergy.selected_norm_in_chart C (mu z rho) (mu_compatible z rho hr hpos) i k p hp]
  simp only [mu, norm_div, norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hpos i k ⟨p, hp⟩)]

theorem pointNorm_independent (C D : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p, 0 < rho i k p) (z : Fin 3 → ℂ) (p : Space) :
    pointNorm C rho z p = pointNorm D rho z p :=
  BeltramiEnergy.selected_norm_independent C (mu z rho) (mu_compatible z rho hr hpos) D p

theorem pointNorm_continuous (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)
    (z : Fin 3 → ℂ) : Continuous (pointNorm C rho z) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hlocal : Continuous (fun q : FrameRegularity.Patch i k => pointNorm C rho z q.val) :=
    ((mu_continuous z rho hcont hpos i k).norm).congr (fun q =>
      (BeltramiEnergy.selected_norm_in_chart C (mu z rho) (mu_compatible z rho hr hpos)
        i k q.val q.property).symm)
  have hon : ContinuousOn (pointNorm C rho z) (chart i k).source :=
    continuousOn_iff_continuous_domRestrict.mpr hlocal
  exact hon.continuousAt ((chart i k).open_source.mem_nhds hp)

/-- This is the l1 size of the three complex coefficients, not a WP norm. -/
def coefficientSize (z : Fin 3 → ℂ) : ℝ := ∑ n : Fin 3, ‖z n‖

theorem coefficientSize_nonneg (z : Fin 3 → ℂ) : 0 ≤ coefficientSize z :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem coefficientSize_single (n : Fin 3) (a : ℂ) : coefficientSize (Pi.single n a) = ‖a‖ := by
  classical
  unfold coefficientSize
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [Pi.single_apply, hbn]
  · simp

/-- Compactness bounds the norm in every chart, with no inverse-density
bound asserted on an entire noncompact chart source. -/
theorem exists_basis_bound (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : Fin 3) i k p, ‖QuadraticDifferential.beltrami n rho i k p‖ ≤ B := by
  have hb (n : Fin 3) : ∃ B : ℝ, ∀ p : Space,
      pointNorm MeasurableFrame.canonicalCover rho (Pi.single n 1) p ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range
      (pointNorm_continuous MeasurableFrame.canonicalCover rho hr hcont hpos (Pi.single n 1))).bddAbove
    exact ⟨B, fun p => hB (Set.mem_range_self p)⟩
  choose B hB using hb
  obtain ⟨R, hR⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  intro n i k p
  have h := hB n p.val
  rw [pointNorm, BeltramiEnergy.selected_norm_in_chart _ _
    (mu_compatible (Pi.single n 1) rho hr hpos) i k p.val p.property] at h
  simpa only [mu, combination_single, one_mul, QuadraticDifferential.beltrami] using
    h.trans ((hR (Set.mem_range_self n)).trans (le_max_right _ _))

theorem combination_bound (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (B : ℝ) (hb : ∀ (n : Fin 3) i k p, ‖QuadraticDifferential.beltrami n rho i k p‖ ≤ B)
    (z : Fin 3 → ℂ) (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    ‖mu z rho i k p‖ ≤ B * coefficientSize z := by
  rw [mu_expansion]
  calc
    _ ≤ ∑ n : Fin 3, ‖conj (z n) * QuadraticDifferential.beltrami n rho i k p‖ := norm_sum_le _ _
    _ ≤ ∑ n : Fin 3, ‖z n‖ * B := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, norm_conj]
      exact mul_le_mul_of_nonneg_left (hb n i k p) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; exact mul_comm _ _

theorem exists_subunit_radius (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ z : Fin 3 → ℂ, coefficientSize z ≤ eps →
      ∀ i k p, ‖mu z rho i k p‖ ≤ 1 / 2 := by
  obtain ⟨B, hB, hb⟩ := exists_basis_bound rho hr hcont hpos
  have hBp : 0 < B := by linarith
  refine ⟨1 / (2 * B), by positivity, ?_⟩
  intro z hz i k p
  calc
    _ ≤ B * coefficientSize z := combination_bound rho B hb z i k p
    _ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hz hBp.le
    _ = 1 / 2 := by field_simp [ne_of_gt hBp]

/-- A constructed qualitative coefficient radius, depending on the specified
metric. It has no asserted numerical value or WP normalization. -/
def radius (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) : ℝ :=
  Classical.choose (exists_subunit_radius rho hr hcont hpos)

theorem radius_pos (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) : 0 < radius rho hr hcont hpos :=
  (Classical.choose_spec (exists_subunit_radius rho hr hcont hpos)).1

theorem radius_bound (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) (z : Fin 3 → ℂ) (hz : coefficientSize z ≤ radius rho hr hcont hpos)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : ‖mu z rho i k p‖ ≤ 1 / 2 :=
  (Classical.choose_spec (exists_subunit_radius rho hr hcont hpos)).2 z hz i k p

theorem selected_memLp (C : MeasurableFrame.Cover)
    (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hcont : ∀ i k, Continuous (rho i k)) (hpos : ∀ i k p, 0 < rho i k p)
    (z : Fin 3 → ℂ) (hz : coefficientSize z ≤ radius rho hr hcont hpos)
    (vol : Measure Space) [IsFiniteMeasure vol] (q : ℝ≥0∞) :
    MemLp (BeltramiEnergy.selected C (mu z rho)) q vol :=
  BeltramiEnergy.selected_memLp C (mu z rho) vol (fun i k => (mu_continuous z rho hcont hpos i k).measurable)
    (1 / 2) (radius_bound rho hr hcont hpos z hz) q



/-- Six real coefficients, without identifying this size with the WP norm. -/
def realCoefficients (u v : Fin 3 → ℝ) : Fin 3 → ℂ := fun n => (u n : ℂ) + I * (v n : ℂ)

theorem realCoefficients_recover (z : Fin 3 → ℂ) :
    realCoefficients (fun n => (z n).re) (fun n => (z n).im) = z := by
  funext n
  apply Complex.ext <;> simp [realCoefficients, Complex.mul_re, Complex.mul_im]

theorem coefficientSize_real_le (u v : Fin 3 → ℝ) :
    coefficientSize (realCoefficients u v) ≤ (∑ n : Fin 3, |u n|) + ∑ n : Fin 3, |v n| := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  exact (norm_add_le _ _).trans_eq (by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs])

theorem real_radius_bound (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) (u v : Fin 3 → ℝ)
    (hz : (∑ n : Fin 3, |u n|) + ∑ n : Fin 3, |v n| ≤ radius rho hr hcont hpos)
    (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) :
    ‖mu (realCoefficients u v) rho i k p‖ ≤ 1 / 2 :=
  radius_bound rho hr hcont hpos _ ((coefficientSize_real_le u v).trans hz) i k p

/-- A nonzero admissible combination at actual infinity, under the same
specified metric inputs used to construct the radius. -/
theorem exists_nonzero_admissible (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
    (hpos : ∀ i k p, 0 < rho i k p) :
    ∃ z : Fin 3 → ℂ, coefficientSize z ≤ radius rho hr hcont hpos ∧
      mu z rho true .zero ⟨infinity, infinity_chart⟩ ≠ 0 ∧
      ∀ i k p, ‖mu z rho i k p‖ ≤ 1 / 2 := by
  let e := radius rho hr hcont hpos
  have he : 0 < e := radius_pos rho hr hcont hpos
  let z : Fin 3 → ℂ := Pi.single 0 ((e / 2 : ℝ) : ℂ)
  have hz : coefficientSize z ≤ e := by
    rw [coefficientSize_single, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos he)]
    linarith
  refine ⟨z, hz, ?_, radius_bound rho hr hcont hpos z hz⟩
  have hq : QuadraticDifferential.sourceField 0 true .zero ⟨infinity, infinity_chart⟩ = -4 := by
    unfold QuadraticDifferential.sourceField
    rw [QuadraticDifferential.infinity_coordinate]
    change QuadraticDifferential.coefficient 0 true .zero 0 -
      QuadraticDifferential.coefficient 2 true .zero 0 = -4
    rw [QuadraticDifferential.branch_models.2.1, QuadraticDifferential.branch_models.2.2.1]
    norm_num
  unfold mu
  rw [combination_single, hq]
  apply div_ne_zero
  · have hn : ((e / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (half_pos he)
    have hn' : ((e / 2 : ℝ) : ℂ) * (-4) ≠ 0 := mul_ne_zero hn (by norm_num)
    simpa using hn'
  · exact_mod_cast ne_of_gt (hpos true .zero ⟨infinity, infinity_chart⟩)

variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (C : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho) (hcont : ∀ i k, Continuous (rho i k))
  (hpos : ∀ i k p, 0 < rho i k p) (vol : Measure Space) [IsFiniteMeasure vol]
  (z : Fin 3 → ℂ) (hz : coefficientSize z ≤ radius rho hr hcont hpos)

/-- The existing nonlinear form now uses actual source quadratic combinations
with a derived, rather than assumed, all-chart subunit bound. -/
def trialForm : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  BeltramiEnergy.form C (mu z rho) s a b c rho hpos vol hcont
    (fun i k => (mu_continuous z rho hcont hpos i k).measurable)
    (1 / 2) (by norm_num) (by norm_num) (radius_bound rho hr hcont hpos z hz)

theorem trialForm_independent (D : MeasurableFrame.Cover) (u v : J → ℝ) :
    trialForm s a b c C rho hr hcont hpos vol z hz u v =
      trialForm s a b c D rho hr hcont hpos vol z hz u v :=
  BeltramiEnergy.form_independent C (mu z rho) s a b c rho hr hpos (mu_compatible z rho hr hpos)
    vol hcont (fun i k => (mu_continuous z rho hcont hpos i k).measurable)
    (1 / 2) (by norm_num) (by norm_num) (radius_bound rho hr hcont hpos z hz) D u v

theorem trialForm_bounds (u : J → ℝ) :
    (1 / 3) * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u ≤
      trialForm s a b c C rho hr hcont hpos vol z hz u u ∧
    trialForm s a b c C rho hr hcont hpos vol z hz u u ≤
      3 * IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u := by
  have h := BeltramiEnergy.form_bounds C (mu z rho) s a b c rho hpos vol hcont
    (fun i k => (mu_continuous z rho hcont hpos i k).measurable)
    (1 / 2) (by norm_num) (by norm_num) (radius_bound rho hr hcont hpos z hz) u
  norm_num at h
  exact h

end Bolza.QuadraticNorm
