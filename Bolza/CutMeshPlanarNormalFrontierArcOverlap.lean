/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalFrontierSubdivision
public import Bolza.CutMeshPlanarNormalRadialPatchOverlap
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalFrontierArcOverlap

open Set
open CutMeshPlanarNormalFrontierSubdivision CutMeshPlanarNormalCapGauge CutMeshPlanarNormalRadialPatchOverlap

variable {S : Set ℂ}

/-- The shared-point tests use the actual two marks of a closed arc. -/
def arcEnds (A : FrontierSubdivision S) (i : Fin (A.length + 1)) : Set ℂ :=
  {A.mark i, A.mark (finRotate (A.length + 1) i)}

theorem arc_range_eq (A : FrontierSubdivision S) (i : Fin (A.length + 1)) :
    range (A.arc i) = arcEnds A i ∪ A.arc i '' Ioo (0 : unitInterval) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    by_cases h₀ : t = 0
    · subst t
      rw [Path.source]
      exact Or.inl (mem_insert _ _)
    by_cases h₁ : t = 1
    · subst t
      rw [Path.target]
      exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
    · have hlt₀ : (0 : unitInterval) < t :=
        lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) (fun h => h₀ h.symm)
      have hlt₁ : t < (1 : unitInterval) :=
        lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2) h₁
      exact Or.inr ⟨t, ⟨hlt₀, hlt₁⟩, rfl⟩
  · rintro (he | ⟨t, _, rfl⟩)
    · rcases (mem_insert_iff.mp he) with he | he
      · exact ⟨0, (Path.source (A.arc i)).trans he.symm⟩
      · exact ⟨1, (Path.target (A.arc i)).trans (mem_singleton_iff.mp he).symm⟩
    · exact mem_range_self _

theorem arc_inter_eq (A : FrontierSubdivision S) {i j : Fin (A.length + 1)} (hij : i ≠ j) :
    range (A.arc i) ∩ range (A.arc j) = arcEnds A i ∩ arcEnds A j := by
  have hm (k : Fin (A.length + 1)) : arcEnds A k ⊆ range A.mark := by
    intro z hz
    rcases mem_insert_iff.mp hz with he | he
    · exact ⟨k, he.symm⟩
    · exact ⟨_, (mem_singleton_iff.mp he).symm⟩
  rw [arc_range_eq A i, arc_range_eq A j]
  ext z
  constructor
  · rintro ⟨hi | hi, hj | hj⟩
    · exact ⟨hi, hj⟩
    · exact (Set.disjoint_left.mp (A.open_avoids_marks j) hj (hm i hi)).elim
    · exact (Set.disjoint_left.mp (A.open_avoids_marks i) hi (hm j hj)).elim
    · exact (Set.disjoint_left.mp (A.open_disjoint hij) hi hj).elim
  · exact fun h => ⟨Or.inl h.1, Or.inl h.2⟩

/-- Two radial sectors agree in their positive-radius region exactly
over the common marked rays. -/
theorem sector_inter_eq_shared_rays (U : CenteredBody ℂ) (A : FrontierSubdivision U.carrier)
    {a b : ℝ} (ha : 0 ≤ a) {i j : Fin (A.length + 1)} (hij : i ≠ j) :
    (radialPatch a b (range (A.arc i)) ∩ radialPatch a b (range (A.arc j))) \ {0} =
      radialPatch a b (arcEnds A i ∩ arcEnds A j) \ {0} := by
  have hs (k : Fin (A.length + 1)) : range (A.arc k) ⊆ frontier U.carrier := by
    intro z hz
    rw [← A.cover]
    exact mem_iUnion.mpr ⟨k, hz⟩
  rw [radialPatch_inter_off_center U (b := b) ha (hs i) (hs j), arc_inter_eq A hij]

/-- If all intersections of distinct frontier pieces are marked, the
interior of each subdivision arc belongs to a single closed piece. -/
theorem exists_open_arc_piece (A : FrontierSubdivision S) {ι : Type*} [Finite ι]
    (P : ι → Set ℂ) (hP : ∀ j, IsClosed (P j))
    (hcover : frontier S ⊆ ⋃ j, P j)
    (hmeet : ∀ j k, j ≠ k → frontier S ∩ (P j ∩ P k) ⊆ range A.mark)
    (i : Fin (A.length + 1)) :
    ∃ j, A.arc i '' Ioo (0 : unitInterval) 1 ⊆ P j := by
  let U := A.arc i '' Ioo (0 : unitInterval) 1
  have hU : U ⊆ frontier S := by
    rintro _ ⟨t, _, rfl⟩
    rw [← A.cover]
    exact mem_iUnion.mpr ⟨i, mem_range_self t⟩
  let m : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : A.arc i m ∈ U := ⟨m, by
    constructor
    · change (0 : ℝ) < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (hU hm))
  let V := ⋃ k : {k : ι // k ≠ j}, P k.val
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun k => hP k.val)
  have huv : U ⊆ P j ∪ V := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (hU hz))
    by_cases he : k = j
    · exact Or.inl (he ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, he⟩, hk⟩)
  have hempty : U ∩ (P j ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz, hzj, hzV⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (A.open_avoids_marks i) hz
      (hmeet j k.val (Ne.symm k.property) ⟨hU hz, hzj, hk⟩)
  have hp : IsPreconnected U := isPreconnected_Ioo.image _ (A.arc i).continuous.continuousOn
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hp (P j) V (hP j) hV huv hempty with h | h
  · exact ⟨j, h⟩
  · have hc : A.arc i m ∈ U ∩ (P j ∩ V) := ⟨hm, hj, h hm⟩
    rw [hempty] at hc
    exact (notMem_empty _ hc).elim

end Bolza.CutMeshPlanarNormalFrontierArcOverlap
