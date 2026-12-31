/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchTrial
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section
namespace Bolza.BranchChart
open Complex
open scoped ContDiff Topology

/-- A fixed holomorphic unit square root near the affine branch value zero. -/
def unitRoot (x : ℂ) : ℂ := exp (log (1 - x ^ 4) / 2)
def baseDomain : Set ℂ := {x | 1 - x ^ 4 ∈ slitPlane}
def parameterDomain : Set ℂ := {w | w ^ 2 ∈ baseDomain}
def affineLocus : Set (ℂ × ℂ) := {p | p.2 ^ 2 = p.1 ^ 5 - p.1 ∧ p.1 ∈ baseDomain}
def parametrization (w : ℂ) : ℂ × ℂ := (w ^ 2, I * w * unitRoot (w ^ 2))
def coordinate (p : ℂ × ℂ) : ℂ := p.2 / (I * unitRoot p.1)

theorem unitRoot_nonzero (x : ℂ) : unitRoot x ≠ 0 := exp_ne_zero _
theorem unitRoot_zero : unitRoot 0 = 1 := by simp [unitRoot]

theorem unitRoot_square (x : ℂ) (hx : x ∈ baseDomain) : unitRoot x ^ 2 = 1 - x ^ 4 := by
  rw [unitRoot, pow_two, ← exp_add]
  have he : log (1 - x ^ 4) / 2 + log (1 - x ^ 4) / 2 = log (1 - x ^ 4) := by ring
  rw [he, exp_log (slitPlane_ne_zero hx)]

theorem analytic_unitRoot (x : ℂ) (hx : x ∈ baseDomain) : ContDiffAt ℂ ω unitRoot x := by
  have hp : ContDiffAt ℂ ω (fun x : ℂ => 1 - x ^ 4) x := contDiffAt_const.sub (contDiffAt_id.pow 4)
  exact Complex.contDiff_exp.contDiffAt.comp x
    (((Complex.contDiffAt_log hx).comp x hp).div_const 2)

theorem base_open : IsOpen baseDomain :=
  isOpen_slitPlane.preimage (continuous_const.sub (continuous_id.pow 4))
theorem locus_relatively_open :
    IsOpen {p : {p : ℂ × ℂ // p.2 ^ 2 = p.1 ^ 5 - p.1} | p.val.1 ∈ baseDomain} :=
  base_open.preimage (continuous_fst.comp continuous_subtypeVal)

theorem parameter_open : IsOpen parameterDomain := base_open.preimage (continuous_id.pow 2)
theorem zero_in_domain : (0 : ℂ) ∈ parameterDomain := by simp [parameterDomain, baseDomain]

theorem parameter_on_curve (w : ℂ) (hw : w ∈ parameterDomain) : parametrization w ∈ affineLocus := by
  refine ⟨?_, hw⟩
  change (I * w * unitRoot (w ^ 2)) ^ 2 = (w ^ 2) ^ 5 - w ^ 2
  rw [mul_pow, mul_pow, I_sq, unitRoot_square _ hw]
  ring

theorem coordinate_parameter (w : ℂ) : coordinate (parametrization w) = w := by
  dsimp [coordinate, parametrization]
  field_simp [unitRoot_nonzero, I_ne_zero]

theorem coordinate_square (p : ℂ × ℂ) (hp : p ∈ affineLocus) : coordinate p ^ 2 = p.1 := by
  dsimp [coordinate]
  rw [div_pow, mul_pow, I_sq, unitRoot_square _ hp.2, hp.1]
  have hn : 1 - p.1 ^ 4 ≠ 0 := slitPlane_ne_zero hp.2
  field_simp [hn]
  <;> ring

theorem coordinate_in_domain (p : ℂ × ℂ) (hp : p ∈ affineLocus) : coordinate p ∈ parameterDomain := by
  change coordinate p ^ 2 ∈ baseDomain
  rw [coordinate_square p hp]
  exact hp.2

theorem parameter_coordinate (p : ℂ × ℂ) (hp : p ∈ affineLocus) : parametrization (coordinate p) = p := by
  apply Prod.ext
  · exact coordinate_square p hp
  · change I * coordinate p * unitRoot (coordinate p ^ 2) = p.2
    rw [coordinate_square p hp]
    dsimp [coordinate]
    field_simp [unitRoot_nonzero, I_ne_zero]

/-- Analytic ambient representative of the inverse chart map at every parameter. -/
theorem analytic_parameter (w : ℂ) (hw : w ∈ parameterDomain) : ContDiffAt ℂ ω parametrization w := by
  have hs : ContDiffAt ℂ ω (fun w : ℂ => w ^ 2) w := contDiffAt_id.pow 2
  have hu : ContDiffAt ℂ ω (fun z : ℂ => unitRoot (z ^ 2)) w :=
    ContDiffAt.comp (g := unitRoot) (f := fun z : ℂ => z ^ 2) w (analytic_unitRoot _ hw) hs
  exact hs.prodMk ((contDiffAt_const.mul contDiffAt_id).mul hu)

/-- Analytic ambient representative of the coordinate map on the affine locus. -/
theorem analytic_coordinate (p : ℂ × ℂ) (hp : p ∈ affineLocus) : ContDiffAt ℂ ω coordinate p := by
  exact contDiffAt_snd.div (contDiffAt_const.mul ((analytic_unitRoot _ hp.2).comp p contDiffAt_fst))
    (mul_ne_zero I_ne_zero (unitRoot_nonzero _))

/-- An actual homeomorphism of the affine curve's open slit locus with an open
complex parameter domain, not a chosen surface manifold structure. -/
def chart : parameterDomain ≃ₜ affineLocus where
  toFun w := ⟨parametrization w, parameter_on_curve w w.property⟩
  invFun p := ⟨coordinate p, coordinate_in_domain p p.property⟩
  left_inv w := Subtype.ext (coordinate_parameter w)
  right_inv p := Subtype.ext (parameter_coordinate p p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro w
    exact ((analytic_parameter w w.property).continuousAt.comp continuous_subtypeVal.continuousAt)
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    exact ((analytic_coordinate p p.property).continuousAt.comp continuous_subtypeVal.continuousAt)

theorem parameter_zero : parametrization 0 = (0, 0) := by simp [parametrization]
theorem parameter_deck (w : ℂ) : parametrization (-w) = ((parametrization w).1, -(parametrization w).2) := by
  simp [parametrization, neg_sq]

/-- The source's invariant trial is exactly the pullback of its base-coordinate
formula along this affine curve chart. -/
def affineTrial {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)
    (p : ℂ × ℂ) : ℝ :=
  ∑ j ∈ s, coef j * ((3 * BranchTrial.sigma4 p.1 - 2) ^ a j *
    (54 * BranchTrial.sigma6 p.1 - 1) ^ b j * BranchTrial.betaSphere p.1 ^ (c j : ℕ))

theorem trial_pullback {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) :
    (fun w => affineTrial s coef a b c (parametrization w)) = BranchTrial.trial s coef a b c := rfl

theorem analytic_trial_in_chart {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) :
    ContDiffAt ℝ ω (fun w => affineTrial s coef a b c (parametrization w)) 0 :=
  BranchTrial.smooth_trial_at_zero s coef a b c

/-- A nonzero genuine point on the parametrized curve and its exact inverse. -/
theorem nonzero_model :
    (1 / 2 : ℂ) ∈ parameterDomain ∧
    parametrization (1 / 2) ∈ affineLocus ∧
    coordinate (parametrization (1 / 2)) = 1 / 2 ∧
    (parametrization (1 / 2)).2 ≠ 0 := by
  have hw : (1 / 2 : ℂ) ∈ parameterDomain := by
    change 1 - ((1 / 2 : ℂ) ^ 2) ^ 4 ∈ slitPlane
    apply Or.inl
    norm_num
  exact ⟨hw, parameter_on_curve _ hw, coordinate_parameter _,
    mul_ne_zero (mul_ne_zero I_ne_zero (by norm_num)) (unitRoot_nonzero _)⟩

theorem trial_model :
    affineTrial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun j => j)
      (parametrization (1 / 2)) = 409 / 289 ∧
    ContDiffAt ℝ ω (fun w => affineTrial Finset.univ (fun _ : Fin 2 => 1)
      (fun _ => 0) (fun _ => 0) (fun j => j) (parametrization w)) 0 :=
  BranchTrial.affine_trial_model

end Bolza.BranchChart
