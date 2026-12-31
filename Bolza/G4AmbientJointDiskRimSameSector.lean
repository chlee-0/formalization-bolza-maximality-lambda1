/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSpliceCells
import Bolza.G4AmbientJointDiskRimSecondCut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSameSector

open Set TauCeti
open G4AmbientJointDiskRimSecondCut (second_cut_in_child initial_span_meet_neighbor)
open G4AmbientJointDiskRimSpliceCells (SectorPath inside_mono_of_hull_subset)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

private theorem foot_on_child_path {W T : Set ℂ} {l r : ℂ}
    (A : SectorPath W T l r) {v w : ℂ} (q : Path v w)
    (hq : q.IsCrosscut (inside A.rim)) (hT : v ∈ T) : v ∈ range A.arc := by
  have hf : frontier (inside A.rim) = A.rim := A.jordan.frontier_filledHull_sdiff
  exact A.trace.subset ⟨hT, subset_filledHull (hf.subset hq.source_mem_frontier)⟩

/-- The two actual arms in a single sector give three paths in
boundary order after both splices. The order records which child
contains the second arm. This construction keeps both arm marks
and all three exact traces of the same enlarged band. -/
theorem splice_two_in_one_sector {W T : Set ℂ} {l r x y v w : ℂ}
    (A : SectorPath W T l r) (hW : IsOpen W) (p : Path x y) (q : Path v w)
    (hp : p.IsCrosscut (inside A.rim)) (hq : q.IsCrosscut (inside A.rim))
    (hdis : Disjoint (range q) (range p))
    (hx : x ∈ range A.arc) (hxl : x ≠ l) (hxr : x ≠ r) (hy : y ∉ W)
    (hv : v ∈ range A.arc) (hvl : v ≠ l) (hvr : v ≠ r) (hw : w ∉ W) :
    ∃ (s t : unitInterval) (qFirst : Bool),
      let l' := if qFirst then q t else p s
      let r' := if qFirst then p s else q t
      let T' := (T ∪ p '' Icc 0 s) ∪ q '' Icc 0 t
      ∃ (L : SectorPath W T' l l') (M : SectorPath W T' l' r') (R : SectorPath W T' r' r),
      0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ (L.hull ∪ M.hull) ∪ R.hull = A.hull ∧
      Disjoint (inside L.rim) (inside M.rim) ∧
      Disjoint (inside L.rim) (inside R.rim) ∧
      Disjoint (inside M.rim) (inside R.rim) ∧
      (L.rim ∪ M.rim) ∪ R.rim = A.rim ∪ (range p ∪ range q) := by
  obtain ⟨C, i, s, B, D, hs₀, hs₁, hB, hD, hcover, _, hsep, hUnion⟩ := A.split hW p hp hx hxl hxr hy
  have hS (j : Bool) : IsJordanCurve (range p ∪ range (C.arc j)) := by
    have h₀ : IsJordanCurve (range p ∪ range (C.arc i)) := hB ▸ B.jordan
    have h₁ : IsJordanCurve (range p ∪ range (C.arc (!i))) := hD ▸ D.jordan
    cases i <;> cases j
    · exact h₀
    · exact h₁
    · exact h₁
    · exact h₀
  obtain ⟨j, hj, hd⟩ := second_cut_in_child A.jordan p q hp hq hdis C hS
  change q.IsCrosscut (inside (range p ∪ range (C.arc j))) at hj
  change Disjoint (q '' Ioo (0 : unitInterval) 1)
    (filledHull (range p ∪ range (C.arc (!j)))) at hd
  have hvT : v ∈ T ∪ p '' Icc 0 s := Or.inl (A.trace.symm.subset hv).1
  have hvs : v ≠ p s := fun h =>
    disjoint_left.mp hdis q.source_mem_range ⟨s, h.symm⟩
  have hBK : B.hull = filledHull (range p ∪ range (C.arc i)) := congrArg filledHull hB
  have hDK : D.hull = filledHull (range p ∪ range (C.arc (!i))) := congrArg filledHull hD
  by_cases he : j = i
  · subst j
    have hqB : q.IsCrosscut (inside B.rim) := hB.symm ▸ hj
    have hdD : Disjoint (q '' Ioo (0 : unitInterval) 1) D.hull := by
      rw [hDK]
      exact hd
    obtain ⟨_, _, t, L, M, ht₀, ht₁, _, _, hLM, _, hdLM, hLMon⟩ :=
      B.split hW q hqB (foot_on_child_path B q hqB hvT) hvl hvs hw
    let R := D.addSpan (initial_span_meet_neighbor q hdD hvT ht₁)
    have hL := inside_mono_of_hull_subset L.jordan B.jordan
      (subset_union_left.trans hLM.subset)
    have hM := inside_mono_of_hull_subset M.jordan B.jordan
      (subset_union_right.trans hLM.subset)
    refine ⟨s, t, true, L, M, R, hs₀, hs₁, ht₀, ht₁, ?_, hdLM,
      hsep.mono_left hL, hsep.mono_left hM, ?_⟩
    · change (L.hull ∪ M.hull) ∪ D.hull = A.hull
      rw [hLM]
      exact hcover
    · change (L.rim ∪ M.rim) ∪ D.rim = _
      rw [hLMon]
      calc
        _ = (B.rim ∪ D.rim) ∪ range q := by ac_rfl
        _ = _ := by rw [hUnion, union_assoc]
  · have he' : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    have hqD : q.IsCrosscut (inside D.rim) := hD.symm ▸ hj
    have hdB : Disjoint (q '' Ioo (0 : unitInterval) 1) B.hull := by
      rw [hBK]
      simpa only [Bool.not_not] using hd
    obtain ⟨_, _, t, M, R, ht₀, ht₁, _, _, hMR, _, hdMR, hMRon⟩ :=
      D.split hW q hqD (foot_on_child_path D q hqD hvT) hvs hvr hw
    let L := B.addSpan (initial_span_meet_neighbor q hdB hvT ht₁)
    have hM := inside_mono_of_hull_subset M.jordan D.jordan
      (subset_union_left.trans hMR.subset)
    have hR := inside_mono_of_hull_subset R.jordan D.jordan
      (subset_union_right.trans hMR.subset)
    refine ⟨s, t, false, L, M, R, hs₀, hs₁, ht₀, ht₁, ?_, hsep.mono_right hM,
      hsep.mono_right hR, hdMR, ?_⟩
    · change (B.hull ∪ M.hull) ∪ R.hull = A.hull
      rw [union_assoc, hMR]
      exact hcover
    · change (B.rim ∪ M.rim) ∪ R.rim = _
      rw [union_assoc, hMRon, ← union_assoc B.rim, hUnion, union_assoc]

end Bolza.G4AmbientJointDiskRimSameSector
