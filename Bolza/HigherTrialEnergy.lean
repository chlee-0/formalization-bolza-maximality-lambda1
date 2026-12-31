/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BeltramiEnergy

@[expose] public section
noncomputable section
namespace Bolza.HigherTrialEnergy
open Complex Topology MeasureTheory
open scoped ENNReal ComplexConjugate
open GluedCurve CurveAtlas FrameChange

/-- Ordered scalar diagonal densities Q1, Q2, Q3, R4, with source signs. -/
def componentDensity (j : Fin 4) (mu a : ℂ) : ℝ :=
  ![-8 * (mu * a * a).re, 8 * ‖mu‖ ^ 2 * ‖a‖ ^ 2,
    -8 * ‖mu‖ ^ 2 * (mu * a * a).re,
    NonlinearEnergy.remainderDensity mu ((‖mu‖ : ℂ) * a)] j

theorem product_phase (q mu a b : ℂ) (hq : ‖q‖ = 1) :
    mu * (conj q) ^ 2 * (q * a) * (q * b) = mu * a * b := by
  have hu : normSq q = 1 := by rw [normSq_eq_norm_sq, hq]; norm_num
  simpa only [mul_comm q a, mul_comm q b] using FormPullback.phase_variation q mu a b hu

theorem remainder_phase (q mu a : ℂ) (hq : ‖q‖ = 1) :
    NonlinearEnergy.remainderDensity (mu * (conj q) ^ 2) (q * a) =
      NonlinearEnergy.remainderDensity mu a := by
  unfold NonlinearEnergy.remainderDensity
  rw [product_phase q mu a a hq, BeltramiEnergy.phase_mu_norm q mu hq]
  simp [norm_mul, hq]

/-- Each summand is invariant by its own pointwise product identity. -/
theorem component_phase (j : Fin 4) (q mu a : ℂ) (hq : ‖q‖ = 1) :
    componentDensity j (mu * (conj q) ^ 2) (q * a) = componentDensity j mu a := by
  fin_cases j
  · change -8 * (mu * (conj q) ^ 2 * (q * a) * (q * a)).re = _
    rw [product_phase q mu a a hq]
    rfl
  · change 8 * ‖mu * (conj q) ^ 2‖ ^ 2 * ‖q * a‖ ^ 2 = _
    rw [BeltramiEnergy.phase_mu_norm q mu hq, norm_mul, hq, one_mul]
    rfl
  · change -8 * ‖mu * (conj q) ^ 2‖ ^ 2 *
      (mu * (conj q) ^ 2 * (q * a) * (q * a)).re = _
    rw [BeltramiEnergy.phase_mu_norm q mu hq, product_phase q mu a a hq]
    rfl
  · change NonlinearEnergy.remainderDensity (mu * (conj q) ^ 2)
      ((‖mu * (conj q) ^ 2‖ : ℂ) * (q * a)) = _
    rw [BeltramiEnergy.phase_mu_norm q mu hq]
    have hw : (‖mu‖ : ℂ) * (q * a) = q * ((‖mu‖ : ℂ) * a) := by ring
    rw [hw, remainder_phase q mu _ hq]
    rfl

variable (C : MeasurableFrame.Cover) (mu : ∀ i k, FrameRegularity.Patch i k → ℂ)
  {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
  (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)

def termDensity (j : Fin 4) (u : J → ℝ) (p : Space) : ℝ :=
  componentDensity j (BeltramiEnergy.selected C mu p)
    (C.coefficient (selectedDensity C rho) s a b c u p)

variable (hr : FrameChange.Compatible rho) (hpos : ∀ i k p, 0 < rho i k p)
  (hc : BeltramiEnergy.Compatible mu)

set_option backward.isDefEq.respectTransparency false in
include hr hpos hc in
theorem termDensity_in_chart (j : Fin 4) (u : J → ℝ) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    termDensity C mu s a b c rho j u p = componentDensity j (mu i k ⟨p, hp⟩)
      (LocalConformalFrame.coefficient i k p hp s a b c u (rho i k ⟨p, hp⟩)) := by
  obtain ⟨l, hl⟩ := C.mem_cell p
  unfold termDensity
  rw [BeltramiEnergy.selected_of_mem C mu hl,
    C.coefficient_of_mem (selectedDensity C rho) s a b c u hl]
  symm
  rw [hc (C.side l) i (C.kind l) k p (C.cellLift l ⟨p, hl⟩).property hp,
    coefficient_change (C.side l) i (C.kind l) k p
      (C.cellLift l ⟨p, hl⟩).property hp s a b c u _ _
      (hpos _ _ _) (hpos _ _ _) (hr _ _ _ _ _ _ _)]
  exact component_phase j _ _ _ (phase_norm (C.side l) i (C.kind l) k p
    (C.cellLift l ⟨p, hl⟩).property hp)

include hr hpos hc in
theorem termDensity_independent (D : MeasurableFrame.Cover) (j : Fin 4) (u : J → ℝ) (p : Space) :
    termDensity C mu s a b c rho j u p = termDensity D mu s a b c rho j u p := by
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  rw [termDensity_in_chart C mu s a b c rho hr hpos hc j u i k p hp,
    termDensity_in_chart D mu s a b c rho hr hpos hc j u i k p hp]

variable (vol : Measure Space) [IsFiniteMeasure vol]
  (hcont : ∀ i k, Continuous (rho i k)) (hm : ∀ i k, Measurable (mu i k))
  (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (hb : ∀ i l p, ‖mu i l p‖ ≤ k)

local notation "d" => C.coefficient (selectedDensity C rho) s a b c
local notation "hd" => fun u => C.coefficient_memLp (selectedDensity C rho) s a b c vol
  (fun j => hcont _ _) (fun j p => hpos _ _ p) u 2
local notation "m" => BeltramiEnergy.selected C mu
local notation "hmu" => Measurable.aestronglyMeasurable
  (BeltramiEnergy.selected_measurable C mu hm) (μ := vol)
local notation "hbound" => Filter.Eventually.of_forall (BeltramiEnergy.selected_bound C mu k hb)
local notation "dw" => HigherEnergy.weighted d m
local notation "hw" => HigherEnergy.weighted_memLp vol d hd m k hk hmu hbound

include hpos hcont hm hk hk1 hb in
theorem termDensity_integrable (j : Fin 4) (u : J → ℝ) :
    Integrable (termDensity C mu s a b c rho j u) vol := by
  fin_cases j
  · exact (GradientForm.variation_integrable hmu hbound (hd u) (hd u)).const_mul (-8)
  · have h := ((hw u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul 8
    apply h.congr
    exact Filter.Eventually.of_forall (fun p => by
      change 8 * ‖dw u p‖ ^ 2 = 8 * ‖m p‖ ^ 2 * ‖d u p‖ ^ 2
      rw [HigherEnergy.weighted_norm, mul_pow]
      ring)
  · have h := (GradientForm.variation_integrable hmu hbound (hw u) (hw u)).const_mul (-8)
    apply h.congr
    exact Filter.Eventually.of_forall (fun p => by
      change -8 * (m p * ((‖m p‖ : ℂ) * d u p) * ((‖m p‖ : ℂ) * d u p)).re =
        -8 * ‖m p‖ ^ 2 * (m p * d u p * d u p).re
      rw [HigherEnergy.cubic_product]
      ring)
  · exact NonlinearEnergy.remainder_integrable hk hk1 hmu hbound (hw u)

/-- The existing signed bilinear forms, evaluated on actual manifold trial coefficients. -/
def termForm (j : Fin 4) : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ :=
  ![GradientForm.l2Form vol d hd m k hmu hbound,
    HigherEnergy.quadratic vol d hd m k hk hmu hbound,
    HigherEnergy.cubic vol d hd m k hk hmu hbound,
    HigherEnergy.quartic vol d hd m k hk hk1 hmu hbound] j

theorem termForm_diag (j : Fin 4) (u : J → ℝ) :
    termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u u =
      ∫ p, termDensity C mu s a b c rho j u p ∂vol := by
  fin_cases j
  · change -8 * (∫ p, (m p * d u p * d u p).re ∂vol) =
      ∫ p, -8 * (m p * d u p * d u p).re ∂vol
    rw [integral_const_mul]
  · change HigherEnergy.quadratic vol d hd m k hk hmu hbound u u =
      ∫ p, 8 * ‖m p‖ ^ 2 * ‖d u p‖ ^ 2 ∂vol
    rw [HigherEnergy.quadratic_diag]
    simpa only [mul_assoc] using
      (integral_const_mul (8 : ℝ) (fun p => ‖m p‖ ^ 2 * ‖d u p‖ ^ 2)).symm
  · change HigherEnergy.cubic vol d hd m k hk hmu hbound u u =
      ∫ p, -8 * ‖m p‖ ^ 2 * (m p * d u p * d u p).re ∂vol
    rw [HigherEnergy.cubic_apply]
    simpa only [mul_assoc] using
      (integral_const_mul (-8 : ℝ) (fun p => ‖m p‖ ^ 2 * (m p * d u p * d u p).re)).symm
  · exact HigherEnergy.quartic_diag vol d hd m k hk hk1 hmu hbound u

theorem termForm_symmetric (j : Fin 4) (u v : J → ℝ) :
    termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u v =
      termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j v u := by
  fin_cases j
  · exact FormPullback.variation_symm vol m (d u) (d v)
  · exact HigherEnergy.quadratic_symm vol d hd m k hk hmu hbound u v
  · exact HigherEnergy.cubic_symm vol d hd m k hk hmu hbound u v
  · exact HigherEnergy.quartic_symm vol d hd m k hk hk1 hmu hbound u v

include hr hc in
theorem termForm_independent (D : MeasurableFrame.Cover) (j : Fin 4) (u v : J → ℝ) :
    termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u v =
      termForm D mu s a b c rho hpos vol hcont hm k hk hk1 hb j u v := by
  have hdg (w : J → ℝ) :
      termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j w w =
        termForm D mu s a b c rho hpos vol hcont hm k hk hk1 hb j w w := by
    rw [termForm_diag, termForm_diag]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (termDensity_independent C mu s a b c rho hr hpos hc D j w))
  have h := hdg (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  rw [termForm_symmetric C mu s a b c rho hpos vol hcont hm k hk hk1 hb j v u,
    termForm_symmetric D mu s a b c rho hpos vol hcont hm k hk hk1 hb j v u] at h
  linarith [hdg u, hdg v]

def dominationConstant (k : ℝ) (j : Fin 4) : ℝ :=
  ![2 * k, 2 * k ^ 2, 2 * k ^ 3, 2 * k ^ 4 / (1 - k)] j

theorem dominationConstant_nonneg (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1) (j : Fin 4) :
    0 ≤ dominationConstant k j := by
  fin_cases j
  · change 0 ≤ 2 * k; positivity
  · change 0 ≤ 2 * k ^ 2; positivity
  · change 0 ≤ 2 * k ^ 3; positivity
  · change 0 ≤ 2 * k ^ 4 / (1 - k); positivity

theorem termForm_domination (j : Fin 4) (u v : J → ℝ) :
    |termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u v| ≤
      dominationConstant k j *
        Real.sqrt (IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont u u) *
        Real.sqrt (IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont v v) := by
  simp only [IntrinsicTrial.referenceForm, NonlinearForm.integralForm_diag]
  fin_cases j
  · exact GradientForm.variation_le_energy hk hmu hbound (hd u) (hd v)
  · exact HigherEnergy.quadratic_domination vol d hd m k hk hmu hbound u v
  · exact HigherEnergy.cubic_domination vol d hd m k hk hmu hbound u v
  · exact HigherEnergy.quartic_domination vol d hd m k hk hk1 hmu hbound u v

local notation "q0" => IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont

/-- Actual separately intrinsic forms now feed B's existing energy-error transfer. -/
theorem termForm_transfer (j : Fin 4) (u v u' v' : J → ℝ) (Eu Ev : ℝ)
    (hEu : q0 (u' - u) (u' - u) ≤ Eu) (hEv : q0 (v' - v) (v' - v) ≤ Ev) :
    |termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u' v' -
      termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j u v| ≤
      dominationConstant k j *
        (Real.sqrt Eu * Real.sqrt (q0 v v) + Real.sqrt (q0 u u) * Real.sqrt Ev +
          Real.sqrt Eu * Real.sqrt Ev) :=
  BilinearTransfer.transfer_of_energy_le q0
    (termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb j)
    (dominationConstant k j) (dominationConstant_nonneg k hk hk1 j)
    (termForm_domination C mu s a b c rho hpos vol hcont hm k hk hk1 hb j)
    u v u' v' Eu Ev hEu hEv

/-- Actual full form is the actual reference plus these four separately intrinsic forms. -/
theorem full_expansion :
    BeltramiEnergy.form C mu s a b c rho hpos vol hcont hm k hk hk1 hb =
      IntrinsicTrial.referenceForm s a b c C rho hpos vol hcont +
        termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb 0 +
        termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb 1 +
        termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb 2 +
        termForm C mu s a b c rho hpos vol hcont hm k hk hk1 hb 3 :=
  BeltramiEnergy.form_expansion C mu s a b c rho hpos vol hcont hm k hk hk1 hb

/-- Nonzero signed components on the genuine non-real graph-chart overlap.
These scalar coefficient fields are not asserted to be actual trial gradients. -/
theorem nonreal_model :
    ∃ (A B : Affine) (hA : A.val.2 ≠ 0) (hB : B.val.2 ≠ 0)
      (p : OverlapTransport.Overlap false true (.graph A hA) (.graph B hB)),
      phase false true (.graph A hA) (.graph B hB) p.val = -I ∧
      ∀ j : Fin 4,
        componentDensity j ((1 / 4 : ℂ) *
          (conj (phase false true (.graph A hA) (.graph B hB) p.val)) ^ 2)
          (phase false true (.graph A hA) (.graph B hB) p.val * 1) =
          ![-2, 1 / 2, -1 / 8, 1 / 40] j := by
  obtain ⟨A, B, hA, hB, p, hp, hq, _, hphase⟩ := FrameChange.nonreal_model
  refine ⟨A, B, hA, hB, ⟨p, hp, hq⟩, hphase, ?_⟩
  intro j
  rw [component_phase j _ _ _ (phase_norm _ _ _ _ _ hp hq)]
  fin_cases j <;> norm_num [componentDensity, NonlinearEnergy.remainderDensity,
    norm_div, Complex.mul_re, Complex.mul_im]

end Bolza.HigherTrialEnergy
