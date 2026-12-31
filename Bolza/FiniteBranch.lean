/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.InfinityChart

@[expose] public section
noncomputable section
namespace Bolza.FiniteBranch
open Complex
open scoped ContDiff Topology

/-- The divided difference of x^5-x at a nonzero branch root. -/
def factor (r x : ℂ) : ℂ := x ^ 4 + r * x ^ 3 + r ^ 2 * x ^ 2 + r ^ 3 * x + r ^ 4 - 1
def unitRoot (r x : ℂ) : ℂ := exp (log (factor r x / 4) / 2)
def baseDomain (r : ℂ) : Set ℂ := {x | factor r x / 4 ∈ slitPlane}
def parameterDomain (r : ℂ) : Set ℂ := {w | r + w ^ 2 ∈ baseDomain r}
def affineLocus (r : ℂ) : Set (ℂ × ℂ) := {p | InfinityChart.curve p ∧ p.1 ∈ baseDomain r}
def parametrization (r w : ℂ) : ℂ × ℂ := (r + w ^ 2, 2 * w * unitRoot r (r + w ^ 2))
def coordinate (r : ℂ) (p : ℂ × ℂ) : ℂ := p.2 / (2 * unitRoot r p.1)

theorem factor_identity (r x : ℂ) (hr : r ^ 4 = 1) : x ^ 5 - x = (x - r) * factor r x := by
  unfold factor
  linear_combination r * hr

theorem factor_center (r : ℂ) (hr : r ^ 4 = 1) : factor r r = 4 := by
  unfold factor
  calc
    _ = 5 * r ^ 4 - 1 := by ring
    _ = 4 := by rw [hr]; norm_num

theorem unitRoot_nonzero (r x : ℂ) : unitRoot r x ≠ 0 := exp_ne_zero _
theorem unitRoot_center (r : ℂ) (hr : r ^ 4 = 1) : unitRoot r r = 1 := by
  simp [unitRoot, factor_center r hr]

theorem unitRoot_square (r x : ℂ) (hx : x ∈ baseDomain r) : unitRoot r x ^ 2 = factor r x / 4 := by
  rw [unitRoot, pow_two, ← exp_add]
  have he : log (factor r x / 4) / 2 + log (factor r x / 4) / 2 = log (factor r x / 4) := by ring
  rw [he, exp_log (slitPlane_ne_zero hx)]

theorem analytic_factor (r : ℂ) : ContDiff ℂ ω (factor r) := by
  exact (((((contDiff_id.pow 4).add (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)).add
    contDiff_const).sub contDiff_const

theorem analytic_unitRoot (r x : ℂ) (hx : x ∈ baseDomain r) : ContDiffAt ℂ ω (unitRoot r) x := by
  have hp : ContDiffAt ℂ ω (fun x => factor r x / 4) x := (analytic_factor r).contDiffAt.div_const 4
  exact Complex.contDiff_exp.contDiffAt.comp x
    (((Complex.contDiffAt_log hx).comp x hp).div_const 2)

theorem base_open (r : ℂ) : IsOpen (baseDomain r) :=
  isOpen_slitPlane.preimage ((analytic_factor r).continuous.div_const 4)
theorem parameter_open (r : ℂ) : IsOpen (parameterDomain r) :=
  (base_open r).preimage (continuous_const.add (continuous_id.pow 2))
theorem locus_relatively_open (r : ℂ) :
    IsOpen {p : {p : ℂ × ℂ // InfinityChart.curve p} | p.val.1 ∈ baseDomain r} :=
  (base_open r).preimage (continuous_fst.comp continuous_subtypeVal)
theorem zero_in_domain (r : ℂ) (hr : r ^ 4 = 1) : (0 : ℂ) ∈ parameterDomain r := by
  simp [parameterDomain, baseDomain, factor_center r hr]

theorem parameter_on_curve (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ parameterDomain r) :
    parametrization r w ∈ affineLocus r := by
  refine ⟨?_, hw⟩
  change (2 * w * unitRoot r (r + w ^ 2)) ^ 2 = (r + w ^ 2) ^ 5 - (r + w ^ 2)
  rw [mul_pow, mul_pow, unitRoot_square r _ hw, factor_identity r _ hr]
  ring

theorem coordinate_parameter (r w : ℂ) : coordinate r (parametrization r w) = w := by
  dsimp [coordinate, parametrization]
  field_simp [unitRoot_nonzero]

theorem coordinate_square (r : ℂ) (hr : r ^ 4 = 1) (p : ℂ × ℂ) (hp : p ∈ affineLocus r) :
    coordinate r p ^ 2 = p.1 - r := by
  dsimp [coordinate]
  rw [div_pow, mul_pow, unitRoot_square r _ hp.2, hp.1, factor_identity r _ hr]
  have hn : factor r p.1 ≠ 0 := by
    intro he
    have h := slitPlane_ne_zero hp.2
    exact h (by rw [he]; simp)
  field_simp [hn]
  <;> ring

theorem coordinate_in_domain (r : ℂ) (hr : r ^ 4 = 1) (p : ℂ × ℂ) (hp : p ∈ affineLocus r) :
    coordinate r p ∈ parameterDomain r := by
  change r + coordinate r p ^ 2 ∈ baseDomain r
  rw [coordinate_square r hr p hp]
  simpa only [add_sub_cancel] using hp.2

theorem parameter_coordinate (r : ℂ) (hr : r ^ 4 = 1) (p : ℂ × ℂ) (hp : p ∈ affineLocus r) :
    parametrization r (coordinate r p) = p := by
  have hx : r + coordinate r p ^ 2 = p.1 := by rw [coordinate_square r hr p hp]; ring
  apply Prod.ext
  · exact hx
  · change 2 * coordinate r p * unitRoot r (r + coordinate r p ^ 2) = p.2
    rw [hx]
    dsimp [coordinate]
    field_simp [unitRoot_nonzero]

theorem analytic_parameter (r w : ℂ) (hw : w ∈ parameterDomain r) :
    ContDiffAt ℂ ω (parametrization r) w := by
  have hs : ContDiffAt ℂ ω (fun w : ℂ => r + w ^ 2) w := contDiffAt_const.add (contDiffAt_id.pow 2)
  have hu : ContDiffAt ℂ ω (fun w => unitRoot r (r + w ^ 2)) w :=
    ContDiffAt.comp (g := unitRoot r) (f := fun w : ℂ => r + w ^ 2) w (analytic_unitRoot r _ hw) hs
  exact hs.prodMk ((contDiffAt_const.mul contDiffAt_id).mul hu)

theorem analytic_coordinate (r : ℂ) (p : ℂ × ℂ) (hp : p ∈ affineLocus r) :
    ContDiffAt ℂ ω (coordinate r) p :=
  contDiffAt_snd.div (contDiffAt_const.mul ((analytic_unitRoot r _ hp.2).comp p contDiffAt_fst))
    (mul_ne_zero (by norm_num) (unitRoot_nonzero _ _))

/-- Four nonzero finite branch charts, uniformly for r^4=1. -/
def chart (r : ℂ) (hr : r ^ 4 = 1) : parameterDomain r ≃ₜ affineLocus r where
  toFun w := ⟨parametrization r w, parameter_on_curve r w hr w.property⟩
  invFun p := ⟨coordinate r p, coordinate_in_domain r hr p p.property⟩
  left_inv w := Subtype.ext (coordinate_parameter r w)
  right_inv p := Subtype.ext (parameter_coordinate r hr p p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro w
    exact (analytic_parameter r w w.property).continuousAt.comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    exact (analytic_coordinate r p p.property).continuousAt.comp continuous_subtypeVal.continuousAt

theorem parameter_zero (r : ℂ) : parametrization r 0 = (r, 0) := by simp [parametrization]
theorem parameter_deck (r w : ℂ) : parametrization r (-w) = ((parametrization r w).1, -(parametrization r w).2) := by
  simp [parametrization]

def transition (r s w : ℂ) : ℂ := coordinate s (parametrization r w)

theorem transition_target (r s w : ℂ) (hr : r ^ 4 = 1) (hs : s ^ 4 = 1)
    (hw : w ∈ parameterDomain r) (hc : r + w ^ 2 ∈ baseDomain s) :
    transition r s w ∈ parameterDomain s :=
  coordinate_in_domain s hs _ ⟨(parameter_on_curve r w hr hw).1, hc⟩

theorem transition_inverse (r s w : ℂ) (hr : r ^ 4 = 1) (hs : s ^ 4 = 1)
    (hw : w ∈ parameterDomain r) (hc : r + w ^ 2 ∈ baseDomain s) :
    transition s r (transition r s w) = w := by
  unfold transition
  rw [parameter_coordinate s hs _ ⟨(parameter_on_curve r w hr hw).1, hc⟩, coordinate_parameter]

theorem analytic_transition (r s w : ℂ) (hr : r ^ 4 = 1)
    (hw : w ∈ parameterDomain r) (hc : r + w ^ 2 ∈ baseDomain s) :
    ContDiffAt ℂ ω (transition r s) w :=
  ContDiffAt.comp (g := coordinate s) (f := parametrization r) w
    (analytic_coordinate s _ ⟨(parameter_on_curve r w hr hw).1, hc⟩) (analytic_parameter r w hw)

/-- Transition from a finite-root chart to the already checked zero-branch chart. -/
def toZero (r w : ℂ) : ℂ := BranchChart.coordinate (parametrization r w)
def fromZero (r w : ℂ) : ℂ := coordinate r (BranchChart.parametrization w)

theorem toZero_target (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ parameterDomain r)
    (hc : r + w ^ 2 ∈ BranchChart.baseDomain) : toZero r w ∈ BranchChart.parameterDomain :=
  BranchChart.coordinate_in_domain _ ⟨(parameter_on_curve r w hr hw).1, hc⟩

theorem fromZero_target (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ BranchChart.parameterDomain)
    (hc : w ^ 2 ∈ baseDomain r) : fromZero r w ∈ parameterDomain r :=
  coordinate_in_domain r hr _ ⟨(BranchChart.parameter_on_curve w hw).1, hc⟩

theorem zero_transition_inverse (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ parameterDomain r)
    (hc : r + w ^ 2 ∈ BranchChart.baseDomain) : fromZero r (toZero r w) = w := by
  unfold fromZero toZero
  rw [BranchChart.parameter_coordinate _ ⟨(parameter_on_curve r w hr hw).1, hc⟩, coordinate_parameter]

theorem zero_transition_reverse (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ BranchChart.parameterDomain)
    (hc : w ^ 2 ∈ baseDomain r) : toZero r (fromZero r w) = w := by
  unfold fromZero toZero
  rw [parameter_coordinate r hr _ ⟨(BranchChart.parameter_on_curve w hw).1, hc⟩,
    BranchChart.coordinate_parameter]

theorem analytic_toZero (r w : ℂ) (hr : r ^ 4 = 1) (hw : w ∈ parameterDomain r)
    (hc : r + w ^ 2 ∈ BranchChart.baseDomain) : ContDiffAt ℂ ω (toZero r) w :=
  ContDiffAt.comp (g := BranchChart.coordinate) (f := parametrization r) w
    (BranchChart.analytic_coordinate _ ⟨(parameter_on_curve r w hr hw).1, hc⟩) (analytic_parameter r w hw)

theorem analytic_fromZero (r w : ℂ) (hw : w ∈ BranchChart.parameterDomain)
    (hc : w ^ 2 ∈ baseDomain r) : ContDiffAt ℂ ω (fromZero r) w :=
  ContDiffAt.comp (g := coordinate r) (f := BranchChart.parametrization) w
    (analytic_coordinate r _ ⟨(BranchChart.parameter_on_curve w hw).1, hc⟩)
    (BranchChart.analytic_parameter w hw)

theorem four_roots : (1 : ℂ) ^ 4 = 1 ∧ (-1 : ℂ) ^ 4 = 1 ∧ I ^ 4 = 1 ∧ (-I) ^ 4 = 1 := by
  norm_num [pow_succ, I_mul_I]

/-- A nonzero parameter on the actual chart at r=1; the curve y coordinate is nonzero. -/
theorem real_model :
    (1 / 2 : ℂ) ∈ parameterDomain 1 ∧
    parametrization 1 (1 / 2) ∈ affineLocus 1 ∧
    (parametrization 1 (1 / 2)).1 = 5 / 4 ∧
    (parametrization 1 (1 / 2)).2 ≠ 0 ∧ coordinate 1 (parametrization 1 (1 / 2)) = 1 / 2 := by
  have hw : (1 / 2 : ℂ) ∈ parameterDomain 1 := by
    change factor 1 (1 + (1 / 2 : ℂ) ^ 2) / 4 ∈ slitPlane
    apply Or.inl
    norm_num [factor]
  exact ⟨hw, parameter_on_curve _ _ (by norm_num) hw, by norm_num [parametrization],
    mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (unitRoot_nonzero _ _), coordinate_parameter _ _⟩

/-- The source affine equation has exactly these five finite branch values. -/
theorem branch_values (x : ℂ) (hx : x ^ 5 - x = 0) :
    x = 0 ∨ x = 1 ∨ x = -1 ∨ x = I ∨ x = -I := by
  have he : x * (x - 1) * (x + 1) * (x - I) * (x + I) = x ^ 5 - x := by
    calc
      _ = x * (x ^ 2 - 1) * (x ^ 2 - I ^ 2) := by ring
      _ = _ := by rw [I_sq]; ring
  have hp := he.trans hx
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hp
  aesop

theorem imaginary_model :
    (1 / 2 : ℂ) ∈ parameterDomain I ∧
    parametrization I (1 / 2) ∈ affineLocus I ∧
    (parametrization I (1 / 2)).1 = I + 1 / 4 ∧
    (parametrization I (1 / 2)).2 ≠ 0 ∧ coordinate I (parametrization I (1 / 2)) = 1 / 2 := by
  have hw : (1 / 2 : ℂ) ∈ parameterDomain I := by
    change factor I (I + (1 / 2 : ℂ) ^ 2) / 4 ∈ slitPlane
    apply Or.inl
    norm_num [factor, pow_succ, I_mul_I]
  exact ⟨hw, parameter_on_curve _ _ four_roots.2.2.1 hw, by norm_num [parametrization],
    mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (unitRoot_nonzero _ _), coordinate_parameter _ _⟩

/-- A genuine nonzero overlap with the checked zero chart; the new parameter
has square -3/4, so the transition is not a constant-mode identity. -/
theorem zero_overlap_model :
    fromZero 1 (1 / 2) ∈ parameterDomain 1 ∧
    toZero 1 (fromZero 1 (1 / 2)) = 1 / 2 ∧
    fromZero 1 (1 / 2) ^ 2 = -3 / 4 := by
  have hw := BranchChart.nonzero_model.1
  have hc : (1 / 2 : ℂ) ^ 2 ∈ baseDomain 1 := by
    change factor 1 ((1 / 2 : ℂ) ^ 2) / 4 ∈ slitPlane
    apply Or.inl
    norm_num [factor]
  refine ⟨fromZero_target _ _ (by norm_num) hw hc,
    zero_transition_reverse _ _ (by norm_num) hw hc, ?_⟩
  have he := coordinate_square 1 (by norm_num) (BranchChart.parametrization (1 / 2))
    ⟨(BranchChart.parameter_on_curve _ hw).1, hc⟩
  change coordinate 1 (BranchChart.parametrization (1 / 2)) ^ 2 = -3 / 4
  calc
    _ = (1 / 2 : ℂ) ^ 2 - 1 := he
    _ = _ := by norm_num

end Bolza.FiniteBranch
