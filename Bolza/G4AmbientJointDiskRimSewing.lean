/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimSewing

open Set TauCeti
open PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)

/-- Sew the four sector collar arcs at their common arm marks.
Each opposite pair is disjoint and adjacent arcs can meet only
at their shared mark. -/
theorem sew_four_arcs {a b c d : ℂ} (p : Path a b) (q : Path b c)
    (r : Path a d) (s : Path d c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hr : Function.Injective r) (hs : Function.Injective s)
    (hpq : ∀ z ∈ range p, z ∈ range q → z = b)
    (hrs : ∀ z ∈ range r, z ∈ range s → z = d)
    (hpr : ∀ z ∈ range p, z ∈ range r → z = a)
    (hqs : ∀ z ∈ range q, z ∈ range s → z = c)
    (hps : Disjoint (range p) (range s)) (hqr : Disjoint (range q) (range r)) :
    IsJordanCurve ((range p ∪ range q) ∪ (range r ∪ range s)) := by
  have hmeet : range (p.trans q) ∩ range (r.trans s) = {a, c} := by
    apply Subset.antisymm
    · simp only [Path.trans_range]
      rintro z ⟨hz | hz, hw | hw⟩
      · exact Or.inl (hpr z hz hw)
      · exact (disjoint_left.mp hps hz hw).elim
      · exact (disjoint_left.mp hqr hz hw).elim
      · exact Or.inr (hqs z hz hw)
    · rintro _ (rfl | rfl)
      · exact ⟨(p.trans q).source_mem_range, (r.trans s).source_mem_range⟩
      · exact ⟨(p.trans q).target_mem_range, (r.trans s).target_mem_range⟩
  simpa only [Path.trans_range] using isJordanCurve_range_union_range_of_inter_eq_pair
    (trans_injective p q hp hq hpq) (trans_injective r s hr hs hrs) hmeet

/-- The outer pieces of the sector cuts give the test for enclosure.
The closed inner pieces, together with the old region, fill the sewn
rim once their only interface with the outer pieces is the rim. -/
theorem filledHull_of_sewn_band {I B C O J : Set ℂ} (hJ : IsJordanCurve J)
    (hB : IsCompact B) (hC : IsClosed C) (hO : IsOpen O)
    (hBO : B ⊆ O) (hcover : O ⊆ B ∪ C)
    (hIJ : I ⊆ B \ C) (hI : I.Nonempty)
    (hmeet : B ∩ C = J) (hout : J ⊆ closure (C \ B)) :
    B = filledHull J ∧ I ⊆ interior (filledHull J) := by
  have hin : B \ C ⊆ interior B := by
    have hsub : O ∩ Cᶜ ⊆ B := fun _ h => (hcover h.1).resolve_right h.2
    exact fun _ h => interior_maximal hsub (hO.inter hC.isOpen_compl) ⟨hBO h.1, h.2⟩
  have hf : frontier B = J := by
    apply Subset.antisymm
    · rw [hB.isClosed.frontier_eq]
      intro z hz
      by_cases hc : z ∈ C
      · exact hmeet.subset ⟨hz.1, hc⟩
      · exact (hz.2 (hin ⟨hz.1, hc⟩)).elim
    · intro z hz
      have hz' := hmeet.symm.subset hz
      have hcl := closure_mono (show C \ B ⊆ Bᶜ from fun _ h => h.2) (hout hz)
      rw [closure_compl] at hcl
      exact ⟨subset_closure hz'.1, hcl⟩
  have he := (hf.symm ▸ hJ : IsJordanCurve (frontier B)).filledHull_frontier_eq
    hB (hI.mono (hIJ.trans hin))
  rw [hf] at he
  refine ⟨he.symm, ?_⟩
  rw [he]
  exact hIJ.trans hin

end Bolza.G4AmbientJointDiskRimSewing
