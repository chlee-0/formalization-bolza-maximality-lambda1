/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.Incidence
import Bolza.PaperSkeleton.MetricPants.ActualCollars
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.MeasureTheory.Measure.Real

/-!
G8. For the two open components after cutting ALL cuffs, put back the
traces for which both *signed* half-collars belong to the same component.
Only the mixed traces remain in the common frontier. This construction
does not identify a self-glued ambient closure with a closed pant.
-/
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.Restore

open Incidence
open Set MeasureTheory Bolza.PaperSkeleton
open Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Theta
open Bolza.PaperSkeleton.ClosedGeodesicsLoops
open Bolza.PaperSkeleton.MetricPants.ActualCollars
open Bolza.PaperSkeleton.MetricPants.FermiStrips
open Bolza.PaperSkeleton.MetricPants.CuffLifts

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

def restored (A : Collars D) (b : Bool) : Set X.val.carrier :=
  D.side b ∪ {x | ∃ i : Fin 3, (∀ s : Bool, tag A (i,s) = b) ∧
    x ∈ range (D.curves i).path}

def remaining (A : Collars D) : Set X.val.carrier :=
  {x | ∃ i : Fin 3, Mixed A i ∧ x ∈ range (D.curves i).path}

theorem cuff_in_closure (A : Collars D) (i : Fin 3) (s : Bool) :
    range (D.curves i).path ⊆ closure (D.side (tag A (i,s))) := by
  rw [← projected_carrier A.deck i]
  refine Subset.trans ?_ (closure_mono (tag_spec A (i,s)))
  rintro _ ⟨z, hz, rfl⟩
  unfold halfImage
  exact image_closure_subset_closure_image (projection_continuous X.val)
    (mem_image_of_mem _ (carrier_subset_closure_half (A.axis i) A.positive s hz))

theorem restored_open (A : Collars D) (b : Bool) : IsOpen (restored A b) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x (hx | ⟨i, hi, hx⟩)
  · exact ⟨D.side b, fun _ hy => Or.inl hy, D.openSide b, hx⟩
  · refine ⟨tubeImage A A.width i, ?_, tubeImage_open A _ _, ?_⟩
    · rw [tubeImage_split A A.positive]
      rintro y ((hy | hy) | hy)
      · exact Or.inr ⟨i, hi, hy⟩
      · exact Or.inl (by rw [← hi false]; exact tag_spec A (i,false) hy)
      · exact Or.inl (by rw [← hi true]; exact tag_spec A (i,true) hy)
    · rw [tubeImage_split A A.positive]
      exact Or.inl (Or.inl hx)

theorem restored_connected (A : Collars D) (b : Bool) :
    IsConnected (restored A b) := by
  refine (D.connectedSide b).subset_closure
    (show D.side b ⊆ restored A b from fun _ hx => Or.inl hx) ?_
  rintro x (hx | ⟨i, hi, hx⟩)
  · exact subset_closure hx
  · rw [← hi false]
    exact cuff_in_closure A i false hx

private theorem side_avoids {x : X.val.carrier} {b : Bool} (hx : x ∈ D.side b)
    {i : Fin 3} (hi : x ∈ range (D.curves i).path) : False := by
  have h : x ∈ D.side false ∪ D.side true := by
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  rw [D.complement] at h
  exact h (mem_iUnion.mpr ⟨i, hi⟩)

private theorem at_cuff (A : Collars D) {b : Bool} {i : Fin 3} {x : X.val.carrier}
    (hx : x ∈ range (D.curves i).path) (hr : x ∈ restored A b) :
    ∀ s : Bool, tag A (i,s) = b := by
  rcases hr with h | ⟨j, hj, h⟩
  · exact (side_avoids (D := D) (i := i) h hx).elim
  · have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (D.disjoint hn) hx h
    subst j
    exact hj

theorem restored_disjoint (A : Collars D) : Disjoint (restored A false) (restored A true) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with h | ⟨i, hi, h⟩
  · rcases hy with h' | ⟨j, _, h'⟩
    · exact Set.disjoint_left.mp D.sides_disjoint h h'
    · exact side_avoids (D := D) (i := j) h h'
  · exact Bool.false_ne_true ((hi false).symm.trans (at_cuff A (i := i) h hy false))

private theorem off_remaining (A : Collars D) {x : X.val.carrier} {b : Bool}
    (hx : x ∈ restored A b) : x ∉ remaining A := by
  rintro ⟨i, hi, h⟩
  have hs := at_cuff A (i := i) h hx
  exact hi ((hs false).trans (hs true).symm)

theorem restored_complement (A : Collars D) :
    restored A false ∪ restored A true = (remaining A)ᶜ := by
  ext x
  constructor
  · rintro (hx | hx) <;> exact off_remaining A hx
  · intro h
    by_cases ho : x ∈ D.side false ∪ D.side true
    · rcases ho with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hx)
    rw [D.complement] at ho
    have htrace : x ∈ ⋃ i, range (D.curves i).path := by
      by_contra hn
      exact ho hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp htrace
    have he : tag A (i,false) = tag A (i,true) := by
      by_contra hn
      exact h ⟨i, hn, hi⟩
    have hr : x ∈ restored A (tag A (i,false)) := by
      refine Or.inr ⟨i, ?_, hi⟩
      intro s
      cases s
      · rfl
      · exact he.symm
    have either (b : Bool) (hb : x ∈ restored A b) :
        x ∈ restored A false ∪ restored A true := by
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    exact either _ hr

theorem restored_frontier (A : Collars D) (b : Bool) :
    frontier (restored A b) = remaining A := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have hu : x ∈ restored A false ∪ restored A true := by
      rw [restored_complement]
      exact hn
    have hnmem : x ∉ restored A b := by
      rw [(restored_open A b).frontier_eq] at hx
      exact hx.2
    cases b
    · exact Set.disjoint_left.mp (Disjoint.frontier_left (restored_open A true)
        (restored_disjoint A)) hx (Or.resolve_left hu hnmem)
    · exact Set.disjoint_left.mp (Disjoint.frontier_left (restored_open A false)
        (restored_disjoint A).symm) hx (Or.resolve_right hu hnmem)
  · intro hx
    rw [(restored_open A b).frontier_eq]
    refine ⟨?_, fun hr => off_remaining A hr hx⟩
    obtain ⟨i, hi, h⟩ := hx
    have hsign : ∃ s : Bool, tag A (i,s) = b := by
      unfold Mixed at hi
      have hs : tag A (i,false) = b ∨ tag A (i,true) = b := by
        revert hi
        generalize tag A (i,false) = a
        generalize tag A (i,true) = c
        cases a <;> cases c <;> cases b <;> decide +kernel
      rcases hs with hl | hr
      · exact ⟨false, hl⟩
      · exact ⟨true, hr⟩
    obtain ⟨s, hs⟩ := hsign
    apply closure_mono (show D.side b ⊆ restored A b from fun _ hy => Or.inl hy)
    rw [← hs]
    exact cuff_in_closure A i s h

theorem restored_eq_side (A : Collars D) (hm : ∀ i, Mixed A i) (b : Bool) :
    restored A b = D.side b := by
  refine Subset.antisymm ?_ (fun _ h => Or.inl h)
  rintro x (hx | ⟨i, h, _⟩)
  · exact hx
  · exact (hm i ((h false).trans (h true).symm)).elim

/-- The two remaining measure inputs refer to the original open sides and
the three original traces, before any restoration. -/
theorem restored_volume (A : Collars D)
    (hz : ∀ i, Model.volume X.val (range (D.curves i).path) = 0) (b : Bool) :
    (Model.volume X.val).real (restored A b) = (Model.volume X.val).real (D.side b) := by
  let U := ⋃ i, range (D.curves i).path
  have hU : Model.volume X.val U = 0 := measure_iUnion_null hz
  have hs : restored A b ⊆ D.side b ∪ U := by
    rintro x (hx | ⟨i, _, hi⟩)
    · exact Or.inl hx
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  have he : Model.volume X.val (restored A b) = Model.volume X.val (D.side b) := by
    refine le_antisymm ((measure_mono hs).trans ?_)
      (measure_mono (show D.side b ⊆ restored A b from fun _ h => Or.inl h))
    calc
      Model.volume X.val (D.side b ∪ U) ≤
          Model.volume X.val (D.side b) + Model.volume X.val U := measure_union_le _ _
      _ = Model.volume X.val (D.side b) := by rw [hU, add_zero]
  exact congrArg ENNReal.toReal he

end Bolza.PaperSkeleton.BersDraft.Restore
