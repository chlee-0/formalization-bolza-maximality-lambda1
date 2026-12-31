/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.FiniteTrial

@[expose] public section
noncomputable section
namespace Bolza.UnbranchedChart
open Complex
open scoped ContDiff Topology

def unitRoot (b x : ℂ) : ℂ := exp (log ((x ^ 5 - x) / b ^ 2) / 2)
def baseDomain (b : ℂ) : Set ℂ := {x | (x ^ 5 - x) / b ^ 2 ∈ slitPlane}
def pointDomain (b : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ baseDomain b ∧ p.2 + b * unitRoot b p.1 ≠ 0}
def affineLocus (b : ℂ) : Set (ℂ × ℂ) := {p | InfinityChart.curve p ∧ p ∈ pointDomain b}
def parametrization (b x : ℂ) : ℂ × ℂ := (x, b * unitRoot b x)

theorem unitRoot_nonzero (b x : ℂ) : unitRoot b x ≠ 0 := exp_ne_zero _
theorem unitRoot_square (b x : ℂ) (hx : x ∈ baseDomain b) : unitRoot b x ^ 2 = (x ^ 5 - x) / b ^ 2 := by
  rw [unitRoot, pow_two, ← exp_add]
  have he : log ((x ^ 5 - x) / b ^ 2) / 2 + log ((x ^ 5 - x) / b ^ 2) / 2 =
      log ((x ^ 5 - x) / b ^ 2) := by ring
  rw [he, exp_log (slitPlane_ne_zero hx)]

theorem center_in_domain (a b : ℂ) (hab : b ^ 2 = a ^ 5 - a) (hb : b ≠ 0) : a ∈ baseDomain b := by
  change (a ^ 5 - a) / b ^ 2 ∈ slitPlane
  rw [← hab, div_self (pow_ne_zero 2 hb)]
  simp

theorem unitRoot_center (a b : ℂ) (hab : b ^ 2 = a ^ 5 - a) (hb : b ≠ 0) : unitRoot b a = 1 := by
  simp [unitRoot, ← hab, div_self (pow_ne_zero 2 hb)]

theorem analytic_ratio (b : ℂ) : ContDiff ℂ ω (fun x : ℂ => (x ^ 5 - x) / b ^ 2) :=
  ((contDiff_id.pow 5).sub contDiff_id).div_const _

theorem analytic_unitRoot (b x : ℂ) (hx : x ∈ baseDomain b) : ContDiffAt ℂ ω (unitRoot b) x :=
  Complex.contDiff_exp.contDiffAt.comp x
    (((Complex.contDiffAt_log hx).comp x (analytic_ratio b).contDiffAt).div_const 2)

theorem base_open (b : ℂ) : IsOpen (baseDomain b) :=
  isOpen_slitPlane.preimage (analytic_ratio b).continuous

theorem point_open (b : ℂ) : IsOpen (pointDomain b) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hx : {q : ℂ × ℂ | q.1 ∈ baseDomain b} ∈ 𝓝 p :=
    ((base_open b).preimage continuous_fst).mem_nhds hp.1
  have hcont : ContinuousAt (fun q : ℂ × ℂ => q.2 + b * unitRoot b q.1) p :=
    continuous_snd.continuousAt.add (continuous_const.continuousAt.mul
      ((analytic_unitRoot b p.1 hp.1).continuousAt.comp continuous_fst.continuousAt))
  have hn : {q : ℂ × ℂ | q.2 + b * unitRoot b q.1 ≠ 0} ∈ 𝓝 p :=
    hcont.eventually (isOpen_compl_singleton.mem_nhds hp.2)
  exact Filter.inter_mem hx hn

theorem locus_relatively_open (b : ℂ) :
    IsOpen {p : {p : ℂ × ℂ // InfinityChart.curve p} | p.val ∈ pointDomain b} :=
  (point_open b).preimage continuous_subtypeVal

theorem parameter_on_curve (b : ℂ) (hb : b ≠ 0) (x : ℂ) (hx : x ∈ baseDomain b) :
    parametrization b x ∈ affineLocus b := by
  refine ⟨?_, hx, ?_⟩
  · change (b * unitRoot b x) ^ 2 = x ^ 5 - x
    rw [mul_pow, unitRoot_square b x hx]
    field_simp [hb]
  · change b * unitRoot b x + b * unitRoot b x ≠ 0
    have he : b * unitRoot b x + b * unitRoot b x = 2 * (b * unitRoot b x) := by ring
    rw [he]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hb (unitRoot_nonzero b x))

/-- The nonvanishing sheet selector, with the actual curve equation, forces
this branch value. The equality is derived, not a chart-soundness input. -/
theorem sheet_identity (b : ℂ) (hb : b ≠ 0) (p : ℂ × ℂ) (hp : p ∈ affineLocus b) :
    p.2 = b * unitRoot b p.1 := by
  have hs := (parameter_on_curve b hb p.1 hp.2.1).1
  change (b * unitRoot b p.1) ^ 2 = p.1 ^ 5 - p.1 at hs
  have hc : p.2 ^ 2 = p.1 ^ 5 - p.1 := hp.1
  have he : (p.2 - b * unitRoot b p.1) * (p.2 + b * unitRoot b p.1) = 0 := by
    linear_combination hc - hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.2.2)

theorem parameter_coordinate (b : ℂ) (hb : b ≠ 0) (p : ℂ × ℂ) (hp : p ∈ affineLocus b) :
    parametrization b p.1 = p := by
  apply Prod.ext
  · rfl
  · exact (sheet_identity b hb p hp).symm

theorem analytic_parameter (b x : ℂ) (hx : x ∈ baseDomain b) : ContDiffAt ℂ ω (parametrization b) x :=
  contDiffAt_id.prodMk (contDiffAt_const.mul (analytic_unitRoot b x hx))

/-- Actual unbranched graph chart with x as its coordinate. -/
def chart (b : ℂ) (hb : b ≠ 0) : baseDomain b ≃ₜ affineLocus b where
  toFun x := ⟨parametrization b x, parameter_on_curve b hb x x.property⟩
  invFun p := ⟨p.val.1, p.property.2.1⟩
  left_inv x := rfl
  right_inv p := Subtype.ext (parameter_coordinate b hb p p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro x
    exact (analytic_parameter b x x.property).continuousAt.comp continuous_subtypeVal.continuousAt
  continuous_invFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _

theorem center_mem (a b : ℂ) (hab : b ^ 2 = a ^ 5 - a) (hb : b ≠ 0) : (a, b) ∈ affineLocus b := by
  have h := parameter_on_curve b hb a (center_in_domain a b hab hb)
  simpa only [parametrization, unitRoot_center a b hab hb, mul_one] using h

/-- Two unbranched sheets agree on an actual overlap; their coordinate transition is x↦x. -/
theorem sheet_overlap (b c : ℂ) (hc : c ≠ 0) (x : ℂ) (hp : parametrization b x ∈ affineLocus c) :
    parametrization c x = parametrization b x :=
  parameter_coordinate c hc _ hp

def finiteTransition (b r x : ℂ) : ℂ := FiniteBranch.coordinate r (parametrization b x)

theorem finite_transition_reconstruct (b r x : ℂ) (hb : b ≠ 0) (hr : r ^ 4 = 1)
    (hx : x ∈ baseDomain b) (hc : x ∈ FiniteBranch.baseDomain r) :
    FiniteBranch.parametrization r (finiteTransition b r x) = parametrization b x :=
  FiniteBranch.parameter_coordinate r hr _ ⟨(parameter_on_curve b hb x hx).1, hc⟩

theorem finite_transition_target (b r x : ℂ) (hb : b ≠ 0) (hr : r ^ 4 = 1)
    (hx : x ∈ baseDomain b) (hc : x ∈ FiniteBranch.baseDomain r) :
    finiteTransition b r x ∈ FiniteBranch.parameterDomain r :=
  FiniteBranch.coordinate_in_domain r hr _ ⟨(parameter_on_curve b hb x hx).1, hc⟩

theorem analytic_finiteTransition (b r x : ℂ) (hb : b ≠ 0)
    (hx : x ∈ baseDomain b) (hc : x ∈ FiniteBranch.baseDomain r) :
    ContDiffAt ℂ ω (finiteTransition b r) x :=
  ContDiffAt.comp (g := FiniteBranch.coordinate r) (f := parametrization b) x
    (FiniteBranch.analytic_coordinate r _ ⟨(parameter_on_curve b hb x hx).1, hc⟩) (analytic_parameter b x hx)

/-- Every point on the actual affine curve is in one of the constructed chart loci. -/
theorem affine_coverage (p : ℂ × ℂ) (hp : InfinityChart.curve p) :
    p ∈ BranchChart.affineLocus ∨
    (∃ r : ℂ, r ^ 4 = 1 ∧ p ∈ FiniteBranch.affineLocus r) ∨
    (∃ b : ℂ, b ≠ 0 ∧ p ∈ affineLocus b) := by
  by_cases hy : p.2 = 0
  · have hpoly : p.1 ^ 5 - p.1 = 0 := by rw [← hp, hy]; norm_num
    by_cases hx : p.1 = 0
    · left
      refine ⟨hp, ?_⟩
      simp [hx, BranchChart.baseDomain]
    · right; left
      have hprod : p.1 * (p.1 ^ 4 - 1) = 0 := by calc
        _ = p.1 ^ 5 - p.1 := by ring
        _ = 0 := hpoly
      have hr : p.1 ^ 4 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hx)
      refine ⟨p.1, hr, hp, ?_⟩
      change FiniteBranch.factor p.1 p.1 / 4 ∈ slitPlane
      rw [FiniteBranch.factor_center p.1 hr]
      norm_num
  · right; right
    refine ⟨p.2, hy, ?_⟩
    simpa only [Prod.eta] using center_mem p.1 p.2 hp hy

/-- Nonzero model on y²=x⁵−x, distinct from the branch charts. -/
theorem model :
    let b : ℂ := (Real.sqrt 30 : ℝ)
    (2, b) ∈ affineLocus b ∧ parametrization b 2 = (2, b) := by
  dsimp
  have hb : (Real.sqrt 30 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 30)).ne'
  have hc : (Real.sqrt 30 : ℂ) ^ 2 = (2 : ℂ) ^ 5 - 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 30 by norm_num)
    norm_num
    exact_mod_cast h
  exact ⟨center_mem 2 _ hc hb, parameter_coordinate _ hb _ (center_mem 2 _ hc hb)⟩

end Bolza.UnbranchedChart
