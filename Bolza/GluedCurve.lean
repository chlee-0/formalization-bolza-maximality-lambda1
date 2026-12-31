/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.UnbranchedTrial
public import Mathlib.Topology.Gluing

@[expose] public section
noncomputable section
namespace Bolza.GluedCurve
open Complex CategoryTheory Topology
open scoped Topology

abbrev Affine := {p : ℂ × ℂ // InfinityChart.curve p}
def affineOverlap : TopologicalSpace.Opens Affine :=
  ⟨{p | p.val.1 ≠ 0}, InfinityChart.overlap_relatively_open⟩

/-- Flattening the subspace representation reuses the already checked transition. -/
def flattenOverlap : affineOverlap ≃ₜ InfinityChart.overlap where
  toFun p := ⟨p.val.val, p.val.property, p.property⟩
  invFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def overlapHomeomorph : affineOverlap ≃ₜ affineOverlap :=
  (flattenOverlap.trans InfinityChart.transition).trans flattenOverlap.symm

def opens (i j : Bool) : TopologicalSpace.Opens Affine := if i = j then ⊤ else affineOverlap

def maps : ∀ i j : Bool, TopCat.of (opens i j) ⟶ TopCat.of (opens j i)
  | false, false => 𝟙 _
  | false, true => TopCat.ofHom ⟨overlapHomeomorph, overlapHomeomorph.continuous_toFun⟩
  | true, false => TopCat.ofHom ⟨overlapHomeomorph.symm, overlapHomeomorph.symm.continuous_toFun⟩
  | true, true => 𝟙 _

set_option backward.isDefEq.respectTransparency false in
/-- Actual two-copy gluing data. Off-diagonal transitions have inverse phases. -/
def core : TopCat.GlueData.MkCore where
  J := Bool
  U := fun _ => TopCat.of Affine
  V := opens
  t := maps
  V_id i := by cases i <;> rfl
  t_id i := by cases i <;> rfl
  t_inter := by
    intro i j k x hx
    cases i <;> cases j <;> cases k
    · exact Set.mem_univ _
    · exact hx
    · exact (overlapHomeomorph x).property
    · exact Set.mem_univ _
    · exact Set.mem_univ _
    · exact (overlapHomeomorph.symm x).property
    · exact hx
    · exact Set.mem_univ _
  cocycle := by
    intro i j k x hx
    cases i <;> cases j <;> cases k
    all_goals first
      | rfl
      | exact congrArg Subtype.val (overlapHomeomorph.symm_apply_apply x)
      | exact congrArg Subtype.val (overlapHomeomorph.apply_symm_apply x)

def data : TopCat.GlueData := TopCat.GlueData.mk' core
/-- The topological gluing of two affine copies; no compactness is assumed. -/
abbrev Space := data.toGlueData.glued

def inclusion (i : Bool) : Affine → Space := data.toGlueData.ι i

theorem inclusion_openEmbedding (i : Bool) : IsOpenEmbedding (inclusion i) :=
  data.ι_isOpenEmbedding i

theorem inclusion_injective (i : Bool) : Function.Injective (inclusion i) :=
  (inclusion_openEmbedding i).isEmbedding.injective

theorem inclusion_cover (p : Space) : ∃ (i : Bool) (a : Affine), inclusion i a = p :=
  data.ι_jointly_surjective p

/-- The zero point in the second affine copy is the actual added infinity point. -/
def infinity : Space := inclusion true ⟨(0, 0), by norm_num [InfinityChart.curve]⟩

theorem glued_overlap (p : affineOverlap) :
    inclusion false p.val = inclusion true (overlapHomeomorph p).val := by
  apply (data.ι_eq_iff_rel false true p.val (overlapHomeomorph p).val).2
  exact ⟨p, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem infinity_not_first : infinity ∉ Set.range (inclusion false) := by
  intro h
  obtain ⟨a, ha⟩ := h
  have hr := (data.ι_eq_iff_rel false true a ⟨(0, 0), by norm_num [InfinityChart.curve]⟩).1 ha
  obtain ⟨p, _, he⟩ := hr
  have hn := (overlapHomeomorph p).property
  change (overlapHomeomorph p).val = ⟨(0, 0), by norm_num [InfinityChart.curve]⟩ at he
  exact hn (congrArg (fun q : Affine => q.val.1) he)

/-- A nonzero actual curve point is identified with its phased inversion. -/
theorem overlap_model :
    ∃ p : affineOverlap, p.val.val.1 = 4 ∧ inclusion false p.val = inclusion true (overlapHomeomorph p).val := by
  let q := InfinityChart.physicalParameter (1 / 2)
  have hq : q ∈ InfinityChart.overlap := InfinityChart.overlap_model.1
  exact ⟨⟨⟨q, hq.1⟩, hq.2⟩, InfinityChart.overlap_model.2.1, glued_overlap _⟩

/-- The gluing adds exactly one point to the first affine copy. -/
theorem point_cases (p : Space) : p ∈ Set.range (inclusion false) ∨ p = infinity := by
  obtain ⟨i, q, rfl⟩ := inclusion_cover p
  cases i
  · exact Or.inl ⟨q, rfl⟩
  · by_cases hx : q.val.1 = 0
    · right
      have hc : q.val.2 ^ 2 = q.val.1 ^ 5 - q.val.1 := q.property
      have he : q.val.2 ^ 2 = 0 := by simpa only [hx, zero_pow (by norm_num : 5 ≠ 0), sub_zero] using hc
      have hy : q.val.2 = 0 := sq_eq_zero_iff.mp he
      apply congrArg (inclusion true)
      apply Subtype.ext
      exact Prod.ext hx hy
    · left
      let a : affineOverlap := ⟨q, hx⟩
      refine ⟨(overlapHomeomorph.symm a).val, ?_⟩
      simpa only [Homeomorph.apply_symm_apply] using glued_overlap (overlapHomeomorph.symm a)

end Bolza.GluedCurve
