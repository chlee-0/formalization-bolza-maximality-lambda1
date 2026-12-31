/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CurveTopology

@[expose] public section
noncomputable section
namespace Bolza.GlobalTrial
open Complex CategoryTheory CategoryTheory.Limits Topology
open GluedCurve

variable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)

theorem continuous_beta : Continuous BranchTrial.betaSphere :=
  Real.continuous_sqrt.comp UnbranchedTrial.smooth_radicand.continuous

theorem continuous_affine : Continuous (fun p : Affine => BranchChart.affineTrial s coef a b c p.val) := by
  have hx : Continuous (fun p : Affine => 3 * BranchTrial.sigma4 p.val.1 - 2) :=
    (continuous_const.mul (BranchTrial.smooth_invariants.1.continuous.comp
      (continuous_fst.comp continuous_subtypeVal))).sub continuous_const
  have hy : Continuous (fun p : Affine => 54 * BranchTrial.sigma6 p.val.1 - 1) :=
    (continuous_const.mul (BranchTrial.smooth_invariants.2.continuous.comp
      (continuous_fst.comp continuous_subtypeVal))).sub continuous_const
  have hb : Continuous (fun p : Affine => BranchTrial.betaSphere p.val.1) :=
    continuous_beta.comp (continuous_fst.comp continuous_subtypeVal)
  apply continuous_finsetSum
  intro j hj
  exact continuous_const.mul (((hx.pow (a j)).mul (hy.pow (b j))).mul (hb.pow (c j : ℕ)))

def affineMap : C(Affine, ℝ) :=
  ⟨fun p => BranchChart.affineTrial s coef a b c p.val, continuous_affine s coef a b c⟩

theorem invariant_forward (p : affineOverlap) :
    affineMap s coef a b c (overlapHomeomorph p).val = affineMap s coef a b c p.val :=
  InfinityChart.trial_inversion s coef a b c p.val.val p.property

theorem invariant_backward (p : affineOverlap) :
    affineMap s coef a b c (overlapHomeomorph.symm p).val = affineMap s coef a b c p.val := by
  have he := invariant_forward s coef a b c (overlapHomeomorph.symm p)
  simpa only [Homeomorph.apply_symm_apply] using he.symm

def morphism (i : Bool) : data.U i ⟶ TopCat.of ℝ := TopCat.ofHom (affineMap s coef a b c)

set_option backward.isDefEq.respectTransparency false in
theorem compatible (q : Bool × Bool) :
    data.diagram.fst q ≫ morphism s coef a b c q.1 =
      data.diagram.snd q ≫ morphism s coef a b c q.2 := by
  obtain ⟨i, j⟩ := q
  cases i <;> cases j
  · ext p; rfl
  · ext p
    change affineMap s coef a b c p.val = affineMap s coef a b c (overlapHomeomorph p).val
    exact (invariant_forward s coef a b c p).symm
  · ext p
    change affineMap s coef a b c p.val = affineMap s coef a b c (overlapHomeomorph.symm p).val
    exact (invariant_backward s coef a b c p).symm
  · ext p; rfl

def descended : data.glued ⟶ TopCat.of ℝ :=
  Multicoequalizer.desc data.diagram (TopCat.of ℝ) (morphism s coef a b c) (compatible s coef a b c)

/-- The actual globally descended invariant trial as a continuous map on the glued curve. -/
def trial : C(Space, ℝ) := (descended s coef a b c).hom

set_option backward.isDefEq.respectTransparency false in
theorem restriction (i : Bool) (p : Affine) :
    trial s coef a b c (inclusion i p) = BranchChart.affineTrial s coef a b c p.val := by
  have he := Multicoequalizer.π_desc data.diagram (TopCat.of ℝ) (morphism s coef a b c)
    (compatible s coef a b c) i
  exact ConcreteCategory.congr_hom he p

theorem continuous_trial : Continuous (trial s coef a b c) := (trial s coef a b c).continuous

theorem at_infinity : trial s coef a b c infinity = BranchChart.affineTrial s coef a b c (0, 0) :=
  restriction s coef a b c true _

/-- Nonconstant actual descended trial: 1+beta is 1 at infinity and 409/289
at the true curve point whose first affine base coordinate is 4. -/
theorem model :
    let f := trial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0) (fun j => j)
    f infinity = 1 ∧ ∃ p : Affine, p.val.1 = 4 ∧ f (inclusion false p) = 409 / 289 := by
  dsimp
  constructor
  · rw [at_infinity]
    norm_num [BranchChart.affineTrial, Fin.sum_univ_two, BranchTrial.sigma4, BranchTrial.sigma6,
      BranchTrial.betaSphere, BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ]
  · let q := InfinityChart.physicalParameter (1 / 2)
    have hq : q ∈ InfinityChart.overlap := InfinityChart.overlap_model.1
    refine ⟨⟨q, hq.1⟩, InfinityChart.overlap_model.2.1, ?_⟩
    rw [restriction]
    exact InfinityChart.overlap_model.2.2.2

end Bolza.GlobalTrial
