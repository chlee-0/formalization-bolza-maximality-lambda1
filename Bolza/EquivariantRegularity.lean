/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.EquivariantTrial

@[expose] public section
noncomputable section
namespace Bolza.EquivariantRegularity
open Complex Topology
open scoped ContDiff Topology Manifold
open GluedCurve CurveAtlas

/-- The actual first-copy coordinates in the prescribed [Z,X,Y] order. -/
def coordinate (n : Fin 3) (x : ℂ) : ℝ := VectorTrial.localCoordinates false x n

def factor (n : Fin 3) (x : ℂ) : ℝ := Real.sqrt (1 - coordinate n x ^ 2)

/-- Every individual radicand is nonzero off the actual six branch values. -/
theorem radicand_ne_zero (n : Fin 3) (x : ℂ) (hx : x ^ 5 - x ≠ 0) :
    1 - coordinate n x ^ 2 ≠ 0 := by
  intro h
  have hp := UnbranchedTrial.radicand_pos x hx
  fin_cases n <;> dsimp [coordinate, VectorTrial.localCoordinates] at h <;>
    simp [UnbranchedTrial.radicand, h] at hp

theorem base_analytic (n : Fin 3) (x : ℂ) (hx : x ^ 5 - x ≠ 0) :
    ContDiffAt ℝ ω (factor n) x :=
  ((contDiff_const.sub ((VectorTrial.local_analytic false n).pow 2)).contDiffAt).sqrt
    (radicand_ne_zero n x hx)

/-- The Z-axis factor itself, rather than the product beta, is quadratic in
an actual zero/infinity uniformizer. -/
theorem zero_factorization (w : ℂ) : factor 0 (w ^ 2) = BranchTrial.radial w := by
  change Real.sqrt (1 - BranchTrial.sphereZ (w ^ 2) ^ 2) = _
  rw [BranchTrial.radial_square, Real.sqrt_sq]
  exact div_nonneg (mul_nonneg (by norm_num) (BranchTrial.normSq_nonneg w))
    (by linarith [BranchTrial.normSq_nonneg (w ^ 2)])

theorem zero_analytic (n : Fin 3) : ContDiffAt ℝ ω (fun w : ℂ => factor n (w ^ 2)) 0 := by
  fin_cases n
  · change ContDiffAt ℝ ω (fun w : ℂ => factor 0 (w ^ 2)) 0
    have he : (fun w : ℂ => factor 0 (w ^ 2)) = BranchTrial.radial := funext zero_factorization
    rw [he]
    exact BranchTrial.smooth_radial.contDiffAt
  · exact ((contDiff_const.sub (((VectorTrial.local_analytic false 1).comp
      (contDiff_id.pow 2)).pow 2)).contDiffAt).sqrt (by norm_num [coordinate, VectorTrial.localCoordinates, BranchTrial.sphereX])
  · exact ((contDiff_const.sub (((VectorTrial.local_analytic false 2).comp
      (contDiff_id.pow 2)).pow 2)).contDiffAt).sqrt (by norm_num [coordinate, VectorTrial.localCoordinates, BranchTrial.sphereY])

/-- The active axis is X at ±1 and Y at ±i. -/
def activeIndex (i : Fin 4) : Fin 3 := if i.val < 2 then 1 else 2

theorem active_factorization (i : Fin 4) (w : ℂ) :
    factor (activeIndex i) (FiniteTrial.root i + w ^ 2) =
      FiniteTrial.radial i w * Real.sqrt (normSq (FiniteTrial.root i + w ^ 2 + FiniteTrial.root i)) := by
  have he (x : ℂ) : coordinate (activeIndex i) x = FiniteTrial.active i x := by
    by_cases hi : i.val < 2 <;> simp [coordinate, activeIndex, VectorTrial.localCoordinates, FiniteTrial.active, hi]
  unfold factor
  rw [he, FiniteTrial.active_factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (FiniteTrial.radial_nonneg i w)]

theorem active_analytic (i : Fin 4) :
    ContDiffAt ℝ ω (fun w : ℂ => factor (activeIndex i) (FiniteTrial.root i + w ^ 2)) 0 := by
  have hx : ContDiff ℝ ω (fun w : ℂ => FiniteTrial.root i + w ^ 2 + FiniteTrial.root i) :=
    (contDiff_const.add (contDiff_id.pow 2)).add contDiff_const
  have hn : ContDiffAt ℝ ω (fun w : ℂ => Real.sqrt
      (normSq (FiniteTrial.root i + w ^ 2 + FiniteTrial.root i))) 0 :=
    (BranchTrial.smooth_normSq.comp hx).contDiffAt.sqrt (by
      fin_cases i <;> norm_num [FiniteTrial.root, normSq_apply])
  have he : (fun w : ℂ => factor (activeIndex i) (FiniteTrial.root i + w ^ 2)) =
      (fun w => FiniteTrial.radial i w * Real.sqrt (normSq (FiniteTrial.root i + w ^ 2 + FiniteTrial.root i))) :=
    funext (active_factorization i)
  rw [he]
  exact (FiniteTrial.smooth_radial i).contDiffAt.mul hn

/-- All three separate factors at each of the four actual finite branch roots. -/
theorem finite_analytic (i : Fin 4) (n : Fin 3) :
    ContDiffAt ℝ ω (fun w : ℂ => factor n (FiniteTrial.root i + w ^ 2)) 0 := by
  by_cases hn : n = activeIndex i
  · subst n; exact active_analytic i
  · have hx : ContDiff ℝ ω (fun w : ℂ => FiniteTrial.root i + w ^ 2) :=
      contDiff_const.add (contDiff_id.pow 2)
    apply ((contDiff_const.sub (((VectorTrial.local_analytic false n).comp hx).pow 2)).contDiffAt).sqrt
    fin_cases i <;> fin_cases n
    all_goals first
      | exact (hn rfl).elim
      | norm_num [coordinate, VectorTrial.localCoordinates, FiniteTrial.root,
          BranchTrial.sphereX, BranchTrial.sphereY, BranchTrial.sphereZ, normSq_apply]

theorem parameter_away (k : Kind) (n : Fin 3) (z : ℂ) (hz : z ∈ parameters k)
    (hy : (parameter k z).2 ≠ 0) :
    ContDiffAt ℝ ω (fun w => factor n (parameter k w).1) z := by
  have hp : (parameter k z).1 ^ 5 - (parameter k z).1 ≠ 0 := by
    rw [← parameter_on_curve k z hz]
    exact pow_ne_zero 2 hy
  exact ContDiffAt.comp (g := factor n) (f := fun w => (parameter k w).1) z (base_analytic n _ hp)
    (contDiffAt_fst.comp z ((analytic_parameter k z hz).restrict_scalars ℝ))

/-- Exact actual parameter domains, with branch centers handled by their
individual quadratic factorizations. -/
theorem parameter_analytic (k : Kind) (n : Fin 3) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => factor n (parameter k w).1) z := by
  cases k with
  | zero =>
    by_cases hz0 : z = 0
    · subst z; exact zero_analytic n
    · apply parameter_away .zero n z hz
      exact mul_ne_zero (mul_ne_zero I_ne_zero hz0) (BranchChart.unitRoot_nonzero _)
  | root r hr =>
    by_cases hz0 : z = 0
    · subst z
      obtain ⟨i, rfl⟩ := AtlasTrial.root_index r hr
      exact finite_analytic i n
    · apply parameter_away (.root r hr) n z hz
      exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) (FiniteBranch.unitRoot_nonzero _ _)
  | graph p hy =>
    exact base_analytic n z (UnbranchedTrial.nonzero_on_domain p.val.2 z hz)

/-- Literal branch factor on the actual curve, before choosing a Borel frame. -/
def branchFactor (n : Fin 3) (p : Space) : ℝ :=
  Real.sqrt (1 - SphereGeneratorAction.coordinates p n ^ 2)

theorem branchFactor_continuous (n : Fin 3) : Continuous (branchFactor n) :=
  Real.continuous_sqrt.comp (continuous_const.sub ((VectorTrial.coordinate_continuous n).pow 2))

/-- Opposite-copy coordinate signs vanish after squaring; infinity is included. -/
theorem branchFactor_restriction (i : Bool) (n : Fin 3) (p : Affine) :
    branchFactor n (inclusion i p) = factor n p.val.1 := by
  unfold branchFactor
  rw [VectorTrial.coordinates_restriction]
  cases i <;> fin_cases n <;> simp [factor, coordinate, VectorTrial.localCoordinates]

theorem branchFactor_in_charts (i : Bool) (k : Kind) (n : Fin 3) (z : ℂ)
    (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => branchFactor n ((chart i k).symm w)) z := by
  apply (parameter_analytic k n z hz).congr_of_eventuallyEq
  filter_upwards [(parameters k).isOpen.mem_nhds hz] with w hw
  rw [chart_inverse i k w hw, branchFactor_restriction]

/-- Real analyticity of each individual branch factor on the actual manifold. -/
theorem branchFactor_analytic (n : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (branchFactor n) := by
  apply contMDiff_iff.mpr
  refine ⟨branchFactor_continuous n, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i, k, he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => branchFactor n ((chart i k).symm w)) (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact (branchFactor_in_charts i k n z hz).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

/-- Component-specific branch factors are retained in the exact literal basis. -/
theorem basis_in_charts (a b : ℕ) (c d : Fin 2) (n : Fin 3)
    (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => EquivariantTrial.basis a b c d
      (SphereGeneratorAction.coordinates ((chart i k).symm w)) n) z := by
  have h (r t u : Fin 3) : ContDiffAt ℝ ω (fun w =>
      EquivariantTrial.component a b c d
        (SphereGeneratorAction.coordinates ((chart i k).symm w) r)
        (SphereGeneratorAction.coordinates ((chart i k).symm w) t)
        (SphereGeneratorAction.coordinates ((chart i k).symm w) u)) z :=
    ((((VectorTrial.coordinates_in_charts i k u z hz).pow _).mul
      ((((VectorTrial.coordinates_in_charts i k r z hz).pow 2).mul
        ((VectorTrial.coordinates_in_charts i k t z hz).pow 2)).pow _)).mul
      ((branchFactor_in_charts i k u z hz).pow _)).mul
      (((branchFactor_in_charts i k r z hz).mul (branchFactor_in_charts i k t z hz)).pow _)
  fin_cases n <;> exact h _ _ _

theorem trial_in_charts {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3)
    (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => EquivariantTrial.trial s coef a b c d ((chart i k).symm w) n) z := by
  exact ContDiffAt.sum (fun j _ => contDiffAt_const.mul (basis_in_charts (a j) (b j) (c j) (d j) n i k z hz))

/-- Global real analytic regularity for the literal trial family,
not the separate invariant-envelope family. -/
theorem trial_analytic {J : Type*} (s : Finset J) (coef : J → ℝ)
    (a b : J → ℕ) (c d : J → Fin 2) (n : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (fun p => EquivariantTrial.trial s coef a b c d p n) := by
  apply contMDiff_iff.mpr
  refine ⟨EquivariantTrial.continuous_trial s coef a b c d n, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i, k, he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => EquivariantTrial.trial s coef a b c d ((chart i k).symm w) n)
      (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact (trial_in_charts s coef a b c d n i k z hz).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

/-- Nonzero local values test the two distinct quadratic branch factors. -/
theorem branch_models : factor 0 ((1 / 2 : ℂ) ^ 2) = 8 / 17 ∧
    factor (activeIndex 0) (FiniteTrial.root 0 + (1 / 2 : ℂ) ^ 2) = 9 / 41 := by
  constructor
  · rw [zero_factorization]
    norm_num [BranchTrial.radial, normSq_apply, pow_two, mul_re, mul_im]
  · rw [active_factorization]
    norm_num [FiniteTrial.radial, FiniteTrial.root, normSq_apply, pow_two, mul_re, mul_im]
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

theorem infinity_factors : (fun n => branchFactor n infinity) = ![0,1,1] := by
  ext n
  fin_cases n <;> norm_num [branchFactor, SphereGeneratorAction.coordinates,
    SphereMarking.surface_infinity, SphereMarking.axis]

/-- An actual nonconstant member uses its axial branch factor: zero at infinity,
nonzero at a genuine nonbranch point, without a chosen physical metric. -/
theorem actual_branch_trial_model :
    let f := fun p => EquivariantTrial.trial (Finset.univ : Finset (Fin 1))
      (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)) p 0;
    f infinity = 0 ∧ ∃ p : Affine, p.val.1 = 4 ∧ f (inclusion false p) = -120 / 289 := by
  dsimp only
  constructor
  · norm_num [EquivariantTrial.trial, EquivariantTrial.basis, EquivariantTrial.component,
      SphereGeneratorAction.coordinates, SphereMarking.surface_infinity, SphereMarking.axis]
  · obtain ⟨p,hx,_⟩ := GluedCurve.overlap_model
    refine ⟨p.val,hx,?_⟩
    have he := VectorTrial.coordinates_restriction false p.val
    rw [hx] at he
    norm_num [EquivariantTrial.trial, EquivariantTrial.basis, EquivariantTrial.component,
      he, VectorTrial.localCoordinates, BranchTrial.sphereZ, BranchTrial.sphereX,
      BranchTrial.sphereY, normSq_apply]
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8),
      show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
    norm_num

end Bolza.EquivariantRegularity
