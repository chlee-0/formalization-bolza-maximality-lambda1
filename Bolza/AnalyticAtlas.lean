/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CurveAtlas
public import Mathlib.Geometry.Manifold.IsManifold.Basic

@[expose] public section
noncomputable section
namespace Bolza.AnalyticAtlas
open Complex Topology
open scoped ContDiff Topology Manifold
open GluedCurve CurveAtlas

/-- The two phased ambient transitions, with identity for a fixed copy. -/
def move (i j : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  if i = j then p else if i then InfinityChart.fromInfinity p else InfinityChart.toInfinity p

set_option backward.isDefEq.respectTransparency false in
theorem move_of_identification (i j : Bool) (a b : Affine)
    (he : inclusion i a = inclusion j b) :
    b.val = move i j a.val ∧ (i ≠ j → a.val.1 ≠ 0) := by
  cases i <;> cases j
  · have hab := inclusion_injective false he
    subst b
    exact ⟨rfl, fun h => (h rfl).elim⟩
  · obtain ⟨p, ha, hb⟩ := (data.ι_eq_iff_rel false true a b).1 he
    change p.val = a at ha
    change (overlapHomeomorph p).val = b at hb
    rw [← ha, ← hb]
    exact ⟨rfl, fun _ => p.property⟩
  · obtain ⟨p, ha, hb⟩ := (data.ι_eq_iff_rel true false a b).1 he
    change p.val = a at ha
    change (overlapHomeomorph.symm p).val = b at hb
    rw [← ha, ← hb]
    exact ⟨rfl, fun _ => p.property⟩
  · have hab := inclusion_injective true he
    subst b
    exact ⟨rfl, fun h => (h rfl).elim⟩

theorem analytic_move (i j : Bool) (p : ℂ × ℂ) (hn : i ≠ j → p.1 ≠ 0) :
    ContDiffAt ℂ ω (move i j) p := by
  cases i <;> cases j
  · exact contDiffAt_id
  · exact InfinityChart.analytic_forward p (hn (by decide))
  · exact InfinityChart.analytic_backward p (hn (by decide))
  · exact contDiffAt_id

/-- The literal analytic ambient representative of every promoted chart transition. -/
def expression (i j : Bool) (k l : Kind) (z : ℂ) : ℂ :=
  coordinate l (move i j (parameter k z))

theorem overlap_data (i j : Bool) (k l : Kind) (z : ℂ)
    (hz : z ∈ ((chart i k).symm.trans (chart j l)).source) :
    z ∈ parameters k ∧ ∃ b : Affine, b ∈ locus l ∧
      inclusion j b = (chart i k).symm z ∧ b.val = move i j (parameter k z) ∧
      (i ≠ j → (parameter k z).1 ≠ 0) := by
  have hz0 : z ∈ parameters k := by
    have h := hz.1
    change z ∈ (chart i k).target at h
    rwa [chart_target] at h
  have hz1 : (chart i k).symm z ∈ (chart j l).source := hz.2
  rw [chart_source] at hz1
  obtain ⟨b, hb, he⟩ := hz1
  let a : Affine := ⟨parameter k z, parameter_on_curve k z hz0⟩
  have hab : inclusion i a = inclusion j b := (chart_inverse i k z hz0).symm.trans he.symm
  have hm := move_of_identification i j a b hab
  exact ⟨hz0, b, hb, he, hm.1, hm.2⟩

theorem transition_formula (i j : Bool) (k l : Kind) (z : ℂ)
    (hz : z ∈ ((chart i k).symm.trans (chart j l)).source) :
    ((chart i k).symm.trans (chart j l)) z = expression i j k l z := by
  obtain ⟨_, b, hb, he, hm, _⟩ := overlap_data i j k l z hz
  change chart j l ((chart i k).symm z) = _
  rw [← he, chart_apply]
  exact (affine_at l ⟨b, hb⟩).trans (congrArg (coordinate l) hm)

theorem analytic_expression (i j : Bool) (k l : Kind) (z : ℂ)
    (hz : z ∈ ((chart i k).symm.trans (chart j l)).source) :
    ContDiffAt ℂ ω (expression i j k l) z := by
  obtain ⟨hz0, b, hb, _, hm, hn⟩ := overlap_data i j k l z hz
  have hc := analytic_coordinate l b hb
  rw [hm] at hc
  exact ContDiffAt.comp (g := coordinate l) (f := fun z => move i j (parameter k z)) z hc
    (ContDiffAt.comp (g := move i j) (f := parameter k) z
      (analytic_move i j (parameter k z) hn) (analytic_parameter k z hz0))

/-- Compatibility is proved on the actual transition source, including both
cross-copy directions; arbitrary values outside chart sources play no role. -/
theorem transition_analytic (i j : Bool) (k l : Kind) :
    ContDiffOn ℂ ω ((chart i k).symm.trans (chart j l))
      ((chart i k).symm.trans (chart j l)).source := by
  have h : ContDiffOn ℂ ω (expression i j k l) ((chart i k).symm.trans (chart j l)).source :=
    fun z hz => (analytic_expression i j k l z hz).contDiffWithinAt
  exact h.congr (fun z hz => transition_formula i j k l z hz)

/-- Complex analytic manifold structure on the actual compact Hausdorff gluing. -/
theorem analytic_manifold : IsManifold 𝓘(ℂ, ℂ) ω Space := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, k, rfl⟩ := he
  obtain ⟨j, l, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using transition_analytic i j k l

attribute [instance] analytic_manifold

end Bolza.AnalyticAtlas
