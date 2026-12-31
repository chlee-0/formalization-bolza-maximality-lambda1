/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.AnnularCut

open Set TauCeti
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

/-- Two disjoint spanning arcs between nested Jordan rims. The second
arc is directed towards the outer rim to form an outer crosscut. -/
structure Cut where
  outer : Set ℂ
  inner : Set ℂ
  x₀ : ℂ
  y₀ : ℂ
  x₁ : ℂ
  y₁ : ℂ
  outerArcs : CuffArcs outer x₀ y₀
  innerArcs : CuffArcs inner x₁ y₁
  nested : filledHull inner ⊆ inside outer
  first : Seam (inside outer \ filledHull inner) x₀ x₁
  second : Seam (inside outer \ filledHull inner) y₁ y₀
  disjoint : Disjoint (range first.path) (range second.path)

/-- Split a rim at the two feet of the spanning arcs. -/
theorem exists_rim_arcs {C : Set ℂ} (hC : IsJordanCurve C) {x y : ℂ}
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : Nonempty (CuffArcs C x y) := by
  obtain ⟨A, B, hA, hB, hu, hi⟩ :=
    hC.exists_injective_path_range_union_eq_and_inter_eq_pair hx hy hne
  refine ⟨⟨(fun s => if s then B else A), ?_, ?_, ?_⟩⟩
  · intro s
    cases s
    · exact hA
    · exact hB
  · exact hu
  · exact hi

def banks (P : Cut) : Set ℂ := range P.first.path ∪ range P.second.path

def traverse (P : Cut) : Path P.x₀ P.y₀ :=
  (P.first.path.trans (P.innerArcs.arc false)).trans P.second.path

theorem traverse_range (P : Cut) : range (traverse P) = banks P ∪ range (P.innerArcs.arc false) := by
  simp only [traverse, banks, Path.trans_range, union_assoc, union_left_comm, union_comm]

theorem rims_disjoint (P : Cut) : Disjoint P.outer P.inner :=
  Set.disjoint_left.mpr fun _ h₀ h₁ => (P.nested (subset_filledHull h₁)).2 h₀

private theorem traverse_injective (P : Cut) : Function.Injective (traverse P) := by
  have hdis : Disjoint (inside P.outer \ filledHull P.inner) P.inner :=
    Set.disjoint_left.mpr fun _ hu hi => hu.2 (subset_filledHull hi)
  have hx₀ : P.x₀ ∉ range (P.innerArcs.arc false) := fun h =>
    Set.disjoint_left.mp (rims_disjoint P) P.outerArcs.source_mem (P.innerArcs.range_subset false h)
  have hy₀ : P.y₀ ∉ range (P.innerArcs.arc false) := fun h =>
    Set.disjoint_left.mp (rims_disjoint P) P.outerArcs.target_mem (P.innerArcs.range_subset false h)
  unfold traverse
  apply Path.injective_trans_trans P.first.injective (P.innerArcs.injective false)
    P.second.injective _ _ P.disjoint
  · exact P.first.inter_target (hdis.mono_right (P.innerArcs.range_subset false)) hx₀
      (P.innerArcs.arc false).source_mem_range
  · rw [inter_comm]
    exact P.second.inter_source (hdis.mono_right (P.innerArcs.range_subset false))
      (P.innerArcs.arc false).target_mem_range hy₀

theorem traverse_crosscut (P : Cut) : (traverse P).IsCrosscut (inside P.outer) := by
  have hi := traverse_injective P
  rw [Path.isCrosscut_def, show frontier (inside P.outer) = P.outer from
    P.outerArcs.isJordanCurve.frontier_filledHull_sdiff]
  refine ⟨hi, P.outerArcs.source_mem, P.outerArcs.target_mem, ?_⟩
  intro t ht
  have hp : traverse P t ∈ range (traverse P) \ {P.x₀, P.y₀} := by
    rw [← Path.image_Ioo_eq_range_sdiff_endpoints hi]
    exact mem_image_of_mem _ ht
  rw [traverse_range] at hp
  rcases hp.1 with (h | h) | h
  · rcases P.first.range_cases h with hU | hx | hx
    · exact hU.1
    · exact (hp.2 (Or.inl hx)).elim
    · exact P.nested (subset_filledHull (hx.symm ▸ P.innerArcs.source_mem))
  · rcases P.second.range_cases h with hU | hx | hx
    · exact hU.1
    · exact P.nested (subset_filledHull (hx.symm ▸ P.innerArcs.target_mem))
    · exact (hp.2 (Or.inr hx)).elim
  · exact P.nested (subset_filledHull (P.innerArcs.range_subset false h))

/-- The filled outer disk split along the spanning arcs and the first
inner rim arc. The interior of the inner disk lies entirely on one side. -/
theorem split_outer (P : Cut) :
    let J (s : Bool) := range (traverse P) ∪ range (P.outerArcs.arc s)
    (∀ s, IsJordanCurve (J s)) ∧ Disjoint (inside (J false)) (inside (J true)) ∧
      inside (J false) ∪ inside (J true) = inside P.outer \ range (traverse P) := by
  have hc := P.outerArcs.isJordanCurve
  have hf : frontier (inside P.outer) = P.outer := hc.frontier_filledHull_sdiff
  have ha (s : Bool) : range (P.outerArcs.arc s) ⊆ frontier (inside P.outer) :=
    hf.symm ▸ P.outerArcs.range_subset s
  have ht := traverse_crosscut P
  exact ⟨fun s => ht.isJordanCurve_range_union_range (inside_open hc)
    (P.outerArcs.injective s) (ha s),
    ht.disjoint_and_union_filledHull_sdiff (inside_open hc) (inside_bounded hc) (hf.symm ▸ hc)
      (P.outerArcs.injective false) (P.outerArcs.injective true) (ha false) (ha true) P.outerArcs.inter_eq⟩

end Bolza.PeakTriple.AnnularCut
