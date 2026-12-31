/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.EnergyGap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Bolza.DiagonalExample
open scoped InnerProductSpace

abbrev H4 := EuclideanSpace ℝ (Fin 4)
abbrev Domain := (⊤ : Submodule ℝ H4)
def fourth : H4 := EuclideanSpace.single 3 1
def triple : Submodule ℝ H4 := (ℝ ∙ fourth)ᗮ

theorem fourth_norm : ‖fourth‖ = 1 := by simp [fourth]
theorem fourth_ne_zero : fourth ≠ 0 := by
  intro h
  have := fourth_norm
  simp [h] at this

theorem triple_dimension : Module.finrank ℝ triple = 3 := by
  letI : Fact (Module.finrank ℝ H4 = 3 + 1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton (n := 3) fourth_ne_zero

def q : Domain →ₗ[ℝ] Domain →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => ⟪(u : H4), (v : H4)⟫_ℝ + (u : H4) 3 * (v : H4) 3
      map_add' := by intros; simp [inner_add_right, mul_add ] <;> ring
      map_smul' := by intros; simp [inner_smul_right ] <;> ring }
  map_add' := by intros; ext; simp [inner_add_left, add_mul ] <;> ring
  map_smul' := by intros; ext; simp [inner_smul_left ] <;> ring

theorem q_apply (u v : Domain) :
    q u v = ⟪(u : H4), (v : H4)⟫_ℝ + (u : H4) 3 * (v : H4) 3 := rfl

theorem q_symmetric (u v : Domain) : q u v = q v u := by
  simp only [q_apply]
  rw [real_inner_comm (u : H4) (v : H4)]
  ring

theorem projection_preserves (v : Domain) : triple.starProjection (v : H4) ∈ Domain :=
  Submodule.mem_top

theorem reference_eigen (e v : Domain) (he : (e : H4) ∈ triple) :
    q e v = (1 : ℝ) * ⟪e, v⟫_ℝ := by
  have hz : (e : H4) 3 = 0 := by
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp he
    simpa [fourth, EuclideanSpace.inner_single_left] using hi
  rw [q_apply, hz, zero_mul, add_zero, one_mul]
  rfl

theorem complement_gap (w : Domain) (hw : (w : H4) ∈ tripleᗮ) :
    (1 + 1 : ℝ) * ‖w‖ ^ 2 ≤ q w w := by
  have hs : (w : H4) ∈ ℝ ∙ fourth := by
    simpa only [triple, Submodule.orthogonal_orthogonal] using hw
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
  have hn : ‖w‖ ^ 2 = a ^ 2 := by
    change ‖(w : H4)‖ ^ 2 = a ^ 2
    rw [← ha, norm_smul, fourth_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hx : ((w : H4) 3) ^ 2 = a ^ 2 := by
    rw [← ha]
    simp [fourth]
  rw [q_apply, real_inner_self_eq_norm_sq]
  change (1 + 1 : ℝ) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + (w : H4) 3 * (w : H4) 3
  nlinarith [hn, hx]

/-- A concrete four-dimensional adapter with a three-dimensional reference level. -/
theorem diagonal_bounds (v : Domain) :
    0 ≤ EnergyGap.deficit Domain q 1 v ∧
      ‖EnergyGap.remainder Domain triple projection_preserves v‖ ^ 2 ≤
        EnergyGap.deficit Domain q 1 v ∧
      q (EnergyGap.remainder Domain triple projection_preserves v)
        (EnergyGap.remainder Domain triple projection_preserves v) ≤
        2 * EnergyGap.deficit Domain q 1 v := by
  simpa only [div_one, (show (1 + 1 : ℝ) = 2 by norm_num)] using
    EnergyGap.projection_bounds Domain triple projection_preserves q 1
    q_symmetric reference_eigen 1 (by norm_num) (by norm_num) complement_gap v

def testVector : Domain := ⟨fourth, Submodule.mem_top⟩

theorem test_deficit : EnergyGap.deficit Domain q 1 testVector = 1 := by
  rw [EnergyGap.deficit, q_apply, real_inner_self_eq_norm_sq]
  have hn : ‖testVector‖ = 1 := fourth_norm
  change ‖testVector‖ ^ 2 + (fourth 3) * (fourth 3) - 1 * ‖testVector‖ ^ 2 = 1
  simp [hn, fourth]

theorem test_projection : triple.starProjection fourth = 0 := by
  apply triple.starProjection_apply_eq_zero_iff.mpr
  change fourth ∈ (ℝ ∙ fourth)ᗮᗮ
  exact (ℝ ∙ fourth).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self fourth)

theorem test_remainder :
    EnergyGap.remainder Domain triple projection_preserves testVector = testVector := by
  apply Subtype.ext
  change fourth - triple.starProjection fourth = fourth
  rw [test_projection, sub_zero]

/-- Both estimates are sharp at a nonzero unit vector, with reference multiplicity three. -/
theorem test_sharp :
    ‖EnergyGap.remainder Domain triple projection_preserves testVector‖ ^ 2 =
      EnergyGap.deficit Domain q 1 testVector ∧
    q (EnergyGap.remainder Domain triple projection_preserves testVector)
      (EnergyGap.remainder Domain triple projection_preserves testVector) =
      2 * EnergyGap.deficit Domain q 1 testVector := by
  rw [test_remainder, test_deficit, q_apply, real_inner_self_eq_norm_sq]
  have hn : ‖testVector‖ = 1 := fourth_norm
  change ‖testVector‖ ^ 2 = 1 ∧ ‖testVector‖ ^ 2 + fourth 3 * fourth 3 = 2 * 1
  norm_num [hn, fourth]

def mixed : Domain :=
  ⟨EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 3 (4 / 5), Submodule.mem_top⟩

theorem mixed_norm_sq : ‖mixed‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(EuclideanSpace.single 0 (3 / 5) : H4) + EuclideanSpace.single 3 (4 / 5),
    (EuclideanSpace.single 0 (3 / 5) : H4) + EuclideanSpace.single 3 (4 / 5)⟫_ℝ = 1
  simp only [inner_add_left, inner_add_right, EuclideanSpace.inner_single_left]
  norm_num

theorem mixed_remainder :
    (EnergyGap.remainder Domain triple projection_preserves mixed : H4) =
      EuclideanSpace.single 3 (4 / 5) := by
  have hp0 : triple.starProjection (EuclideanSpace.single 0 (3 / 5)) =
      EuclideanSpace.single 0 (3 / 5) := by
    apply triple.starProjection_eq_self_iff.mpr
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    norm_num [fourth, EuclideanSpace.inner_single_left]
  have hp3 : triple.starProjection (EuclideanSpace.single 3 (4 / 5)) = 0 := by
    apply triple.starProjection_apply_eq_zero_iff.mpr
    apply (ℝ ∙ fourth).le_orthogonal_orthogonal
    apply Submodule.mem_span_singleton.mpr
    refine ⟨4 / 5, ?_⟩
    ext i
    by_cases hi : i = 3 <;> simp [fourth, hi]
  change EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 3 (4 / 5) -
    triple.starProjection (EuclideanSpace.single 0 (3 / 5) + EuclideanSpace.single 3 (4 / 5)) = _
  rw [map_add, hp0, hp3, add_zero]
  abel

theorem mixed_deficit : EnergyGap.deficit Domain q 1 mixed = 16 / 25 := by
  rw [EnergyGap.deficit, q_apply, real_inner_self_eq_norm_sq]
  change ‖mixed‖ ^ 2 + (mixed : H4) 3 * (mixed : H4) 3 - 1 * ‖mixed‖ ^ 2 = _
  norm_num [mixed_norm_sq, mixed]

/-- A mixed unit vector saturates both the L2 leakage and Dirichlet-energy bounds. -/
theorem mixed_sharp :
    ‖mixed‖ ^ 2 = 1 ∧ EnergyGap.deficit Domain q 1 mixed = 16 / 25 ∧
    ‖EnergyGap.remainder Domain triple projection_preserves mixed‖ ^ 2 = 16 / 25 ∧
    q (EnergyGap.remainder Domain triple projection_preserves mixed)
      (EnergyGap.remainder Domain triple projection_preserves mixed) = 32 / 25 := by
  refine ⟨mixed_norm_sq, mixed_deficit, ?_, ?_⟩
  · change ‖(EnergyGap.remainder Domain triple projection_preserves mixed : H4)‖ ^ 2 = _
    rw [mixed_remainder]
    norm_num
  · rw [q_apply, mixed_remainder]
    norm_num [EuclideanSpace.inner_single_left]

end Bolza.DiagonalExample
