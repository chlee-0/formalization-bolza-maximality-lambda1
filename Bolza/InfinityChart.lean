/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BranchChart

@[expose] public section
noncomputable section
namespace Bolza.InfinityChart
open Complex
open scoped ContDiff Topology

/-- The two affine copies use the same equation, with coordinates (x,y) and (t,v). -/
def curve (p : ℂ × ℂ) : Prop := p.2 ^ 2 = p.1 ^ 5 - p.1
def overlap : Set (ℂ × ℂ) := {p | curve p ∧ p.1 ≠ 0}
def toInfinity (p : ℂ × ℂ) : ℂ × ℂ := (1 / p.1, I * p.2 / p.1 ^ 3)
def fromInfinity (p : ℂ × ℂ) : ℂ × ℂ := (1 / p.1, -I * p.2 / p.1 ^ 3)

theorem forward_curve (p : ℂ × ℂ) (hp : p ∈ overlap) : toInfinity p ∈ overlap := by
  exact ⟨CurveInversion.phased_lift_on_curve _ _ hp.2 hp.1, one_div_ne_zero hp.2⟩

theorem backward_curve (p : ℂ × ℂ) (hp : p ∈ overlap) : fromInfinity p ∈ overlap := by
  have hc := CurveInversion.phased_lift_on_curve _ _ hp.2 hp.1
  refine ⟨?_, one_div_ne_zero hp.2⟩
  change (-I * p.2 / p.1 ^ 3) ^ 2 = (1 / p.1) ^ 5 - 1 / p.1
  calc
    _ = (I * p.2 / p.1 ^ 3) ^ 2 := by ring
    _ = _ := hc

theorem backward_forward (p : ℂ × ℂ) (hx : p.1 ≠ 0) : fromInfinity (toInfinity p) = p := by
  apply Prod.ext
  · simp [fromInfinity, toInfinity]
  · dsimp [fromInfinity, toInfinity]
    calc
      _ = -(I ^ 2) * p.2 := by field_simp [hx]
      _ = p.2 := by rw [I_sq]; ring

theorem forward_backward (p : ℂ × ℂ) (hx : p.1 ≠ 0) : toInfinity (fromInfinity p) = p := by
  apply Prod.ext
  · simp [fromInfinity, toInfinity]
  · dsimp [fromInfinity, toInfinity]
    calc
      _ = -(I ^ 2) * p.2 := by field_simp [hx]
      _ = p.2 := by rw [I_sq]; ring

theorem analytic_forward (p : ℂ × ℂ) (hx : p.1 ≠ 0) : ContDiffAt ℂ ω toInfinity p :=
  (contDiffAt_const.div contDiffAt_fst hx).prodMk
    ((contDiffAt_const.mul contDiffAt_snd).div (contDiffAt_fst.pow 3) (pow_ne_zero 3 hx))

theorem analytic_backward (p : ℂ × ℂ) (hx : p.1 ≠ 0) : ContDiffAt ℂ ω fromInfinity p :=
  (contDiffAt_const.div contDiffAt_fst hx).prodMk
    ((contDiffAt_const.mul contDiffAt_snd).div (contDiffAt_fst.pow 3) (pow_ne_zero 3 hx))

theorem overlap_relatively_open : IsOpen {p : {p : ℂ × ℂ // curve p} | p.val.1 ≠ 0} :=
  isOpen_ne_fun (continuous_fst.comp continuous_subtypeVal) continuous_const

/-- The actual analytic gluing transition on the nonzero affine overlap.
The inverse phase is -i; the +i lift is not an involution. -/
def transition : overlap ≃ₜ overlap where
  toFun p := ⟨toInfinity p, forward_curve p p.property⟩
  invFun p := ⟨fromInfinity p, backward_curve p p.property⟩
  left_inv p := Subtype.ext (backward_forward p p.property.2)
  right_inv p := Subtype.ext (forward_backward p p.property.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    exact (analytic_forward p p.property.2).continuousAt.comp continuous_subtypeVal.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    exact (analytic_backward p p.property.2).continuousAt.comp continuous_subtypeVal.continuousAt

/-- The zero-branch parameter in the second (t,v) copy represents infinity.
This ambient affine formula is only the punctured part of that chart. -/
def physicalParameter (w : ℂ) : ℂ × ℂ := fromInfinity (BranchChart.parametrization w)

theorem physical_on_curve (w : ℂ) (hw : w ∈ BranchChart.parameterDomain) (hn : w ≠ 0) :
    physicalParameter w ∈ overlap := by
  apply backward_curve
  exact ⟨(BranchChart.parameter_on_curve w hw).1, pow_ne_zero 2 hn⟩

theorem physical_transition (w : ℂ) (hn : w ≠ 0) :
    toInfinity (physicalParameter w) = BranchChart.parametrization w :=
  forward_backward _ (pow_ne_zero 2 hn)

theorem physical_laurent (w : ℂ) (hn : w ≠ 0) :
    physicalParameter w = (1 / w ^ 2, BranchChart.unitRoot (w ^ 2) / w ^ 5) := by
  apply Prod.ext
  · rfl
  · dsimp [physicalParameter, fromInfinity, BranchChart.parametrization]
    calc
      _ = -(I ^ 2) * BranchChart.unitRoot (w ^ 2) / w ^ 5 := by field_simp [hn]
      _ = _ := by rw [I_sq]; ring

theorem analytic_physical (w : ℂ) (hw : w ∈ BranchChart.parameterDomain) (hn : w ≠ 0) :
    ContDiffAt ℂ ω physicalParameter w :=
  ContDiffAt.comp (g := fromInfinity) (f := BranchChart.parametrization) w
    (analytic_backward _ (pow_ne_zero 2 hn)) (BranchChart.analytic_parameter w hw)

/-- Literal stereographic transformation under base inversion. -/
theorem sphere_inversion (z : ℂ) (hz : z ≠ 0) :
    BranchTrial.sphereX (1 / z) = BranchTrial.sphereX z ∧
    BranchTrial.sphereY (1 / z) = -BranchTrial.sphereY z ∧
    BranchTrial.sphereZ (1 / z) = -BranchTrial.sphereZ z := by
  have hn : normSq z ≠ 0 := fun he => hz (Complex.normSq_eq_zero.mp he)
  have hd : 1 + normSq z ≠ 0 := ne_of_gt (by linarith [BranchTrial.normSq_nonneg z])
  have hd' : normSq z + 1 ≠ 0 := by linarith [BranchTrial.normSq_nonneg z]
  simp only [BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ,
    one_div, inv_re, inv_im, normSq_inv]
  constructor
  · field_simp [hn, hd, hd'] <;> ring
  constructor
  · field_simp [hn, hd, hd'] <;> ring
  · field_simp [hn, hd, hd'] <;> ring

theorem invariants_inversion (z : ℂ) (hz : z ≠ 0) :
    BranchTrial.sigma4 (1 / z) = BranchTrial.sigma4 z ∧
    BranchTrial.sigma6 (1 / z) = BranchTrial.sigma6 z ∧
    BranchTrial.betaSphere (1 / z) = BranchTrial.betaSphere z := by
  obtain ⟨hX, hY, hZ⟩ := sphere_inversion z hz
  have hY4 : (-BranchTrial.sphereY z) ^ 4 = BranchTrial.sphereY z ^ 4 := by ring
  have hZ4 : (-BranchTrial.sphereZ z) ^ 4 = BranchTrial.sphereZ z ^ 4 := by ring
  simp only [BranchTrial.sigma4, BranchTrial.sigma6, BranchTrial.betaSphere, hX, hY, hZ, neg_sq, hY4, hZ4]
  simp

theorem trial_inversion {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)
    (p : ℂ × ℂ) (hx : p.1 ≠ 0) :
    BranchChart.affineTrial s coef a b c (toInfinity p) = BranchChart.affineTrial s coef a b c p := by
  obtain ⟨h4, h6, hb⟩ := invariants_inversion p.1 hx
  simp only [BranchChart.affineTrial, toInfinity, h4, h6, hb]

/-- The expression in the second copy extends the physical punctured trial
across its infinity point, with the same analytic branch basis. -/
theorem trial_extension {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)
    (w : ℂ) (hn : w ≠ 0) :
    BranchChart.affineTrial s coef a b c (physicalParameter w) = BranchTrial.trial s coef a b c w := by
  rw [← trial_inversion s coef a b c (physicalParameter w) (one_div_ne_zero (pow_ne_zero 2 hn)),
    physical_transition w hn]
  rfl

theorem analytic_extension {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2) :
    ContDiffAt ℝ ω (fun w => BranchChart.affineTrial s coef a b c (BranchChart.parametrization w)) 0 :=
  BranchChart.analytic_trial_in_chart s coef a b c

/-- Nonzero overlap test: the first affine copy has x=4, the infinity copy t=1/4. -/
theorem overlap_model :
    physicalParameter (1 / 2) ∈ overlap ∧ (physicalParameter (1 / 2)).1 = 4 ∧
    toInfinity (physicalParameter (1 / 2)) = BranchChart.parametrization (1 / 2) ∧
    BranchChart.affineTrial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0)
      (fun _ => 0) (fun j => j) (physicalParameter (1 / 2)) = 409 / 289 := by
  refine ⟨physical_on_curve _ BranchChart.nonzero_model.1 (by norm_num), ?_,
    physical_transition _ (by norm_num), ?_⟩
  · norm_num [physicalParameter, fromInfinity, BranchChart.parametrization]
  · rw [trial_extension _ _ _ _ _ _ (by norm_num)]
    exact BranchTrial.affine_trial_model.1

end Bolza.InfinityChart
