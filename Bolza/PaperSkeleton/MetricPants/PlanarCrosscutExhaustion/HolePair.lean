/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Hole
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HolePair

open Set TauCeti
open Domain Hole

/-- Replace the old arc only on the side that contains the hole. -/
def replace {x y : ℂ} (J : Bool → Set ℂ) (A B : Path x y) (i s : Bool) : Set ℂ :=
  if s = i then (J s \ (range A \ {x, y})) ∪ range B else J s

private theorem crosscut_of_hole {C J : Set ℂ} {x y : ℂ} {A B : Path x y}
    (hJ : IsJordanCurve J) (hC : IsJordanCurve C)
    (hCA : range B ∪ range A = C) (hH : inside C ⊆ inside J)
    (hA : range A ⊆ J) (hBi : Function.Injective B)
    (hB : Disjoint (range B \ {x, y}) J) :
    B.IsCrosscut (inside J) := by
  have hcl : filledHull C ⊆ closure (inside J) := by
    rw [← hC.closure_filledHull_sdiff]
    exact closure_mono hH
  rw [Path.isCrosscut_def, show frontier (inside J) = J from hJ.frontier_filledHull_sdiff]
  refine ⟨hBi, hA A.source_mem_range, hA A.target_mem_range, ?_⟩
  intro t ht
  have hp : B t ∈ range B \ {x, y} := by
    rw [← Path.image_Ioo_eq_range_sdiff_endpoints hBi]
    exact mem_image_of_mem _ ht
  have hpC : B t ∈ C := hCA ▸ Or.inl hp.1
  have hpcl := hcl (subset_filledHull hpC)
  by_contra hpU
  have hpfront : B t ∈ frontier (inside J) := by
    rw [(inside_open hJ).frontier_eq]
    exact ⟨hpcl, hpU⟩
  rw [show frontier (inside J) = J from hJ.frontier_filledHull_sdiff] at hpfront
  exact Set.disjoint_left.mp hB hp hpfront

private theorem excise_side {C J : Set ℂ} {x y : ℂ} {A B : Path x y}
    (hJ : IsJordanCurve J) (hC : IsJordanCurve C)
    (hCA : range B ∪ range A = C) (hH : inside C ⊆ inside J)
    (hAi : Function.Injective A) (hA : range A ⊆ J)
    (hBi : Function.Injective B) (hB : Disjoint (range B \ {x, y}) J) :
    IsJordanCurve ((J \ (range A \ {x, y})) ∪ range B) ∧
      inside ((J \ (range A \ {x, y})) ∪ range B) = inside J \ filledHull C ∧
      filledHull C ⊆ closure (inside J) := by
  have hf : frontier (inside J) = J := hJ.frontier_filledHull_sdiff
  have hd : IsJordanCurve (frontier (inside J)) := hf.symm ▸ hJ
  have hc : B.IsCrosscut (inside J) := crosscut_of_hole hJ hC hCA hH hA hBi hB
  obtain ⟨R, _, _, _, hr, hfront, he, _, _⟩ :=
    excise_hole A B (inside_open hJ) (inside_bounded hJ) hd hAi
      (hf.symm ▸ hA) hc (hCA.symm ▸ hH)
  have htrace : range B ∪ range R = (J \ (range A \ {x, y})) ∪ range B := by
    calc
      range B ∪ range R = frontier (inside (range B ∪ range R)) :=
        hr.frontier_filledHull_sdiff.symm
      _ = (J \ (range A \ {x, y})) ∪ range B := by rw [he, hfront, hf]
  refine ⟨htrace ▸ hr, ?_, ?_⟩
  · rw [← htrace, he, hCA]
  · rw [← hC.closure_filledHull_sdiff]
    exact closure_mono hH

private theorem disjoint_other {U V K : Set ℂ} (hV : IsOpen V)
    (hd : Disjoint U V) (hK : K ⊆ closure U) : Disjoint K V := by
  have hs : U ⊆ Vᶜ := fun _ hu hv => Set.disjoint_left.mp hd hu hv
  have hc := closure_minimal hs hV.isClosed_compl
  exact Set.disjoint_left.mpr fun _ hk => hc (hK hk)

private theorem union_sdiff_left {U V K : Set ℂ} (h : Disjoint K V) :
    (U \ K) ∪ V = (U ∪ V) \ K := by
  classical
  ext z
  have hz : z ∈ V → z ∉ K := fun hv hk => Set.disjoint_left.mp h hk hv
  simp only [mem_union, mem_sdiff]
  tauto

/-- A connected hole goes to exactly one side. Remove its closed hull from
the union by replacing the old frontier arc on that side. -/
theorem excise_from_pair {C : Set ℂ} {x y : ℂ}
    (J : Bool → Set ℂ) (A B : Path x y)
    (hJ : ∀ s, IsJordanCurve (J s))
    (hd : Disjoint (inside (J false)) (inside (J true)))
    (hC : IsJordanCurve C) (hCA : range B ∪ range A = C)
    (hH : inside C ⊆ inside (J false) ∪ inside (J true))
    (hAi : Function.Injective A) (hBi : Function.Injective B)
    (hA : ∀ s, range A ⊆ J s) (hB : ∀ s, Disjoint (range B \ {x, y}) (J s)) :
    ∃ i : Bool, (∀ s, IsJordanCurve (replace J A B i s)) ∧
      Disjoint (inside (replace J A B i false)) (inside (replace J A B i true)) ∧
      inside (replace J A B i false) ∪ inside (replace J A B i true) =
        (inside (J false) ∪ inside (J true)) \ filledHull C := by
  rcases subset_one_side hC.isConnected_filledHull_sdiff
    (inside_open (hJ false)) (inside_open (hJ true)) hd hH with h | h
  · obtain ⟨hj, he, hc⟩ :=
      excise_side (hJ false) hC hCA h hAi (hA false) hBi (hB false)
    refine ⟨false, ?_, ?_, ?_⟩
    · intro s
      cases s
      · simpa [replace] using hj
      · simpa [replace] using hJ true
    · simpa [replace, he] using hd.mono_left
        (sdiff_subset : inside (J false) \ filledHull C ⊆ inside (J false))
    · simpa [replace, he] using union_sdiff_left (U := inside (J false))
        (disjoint_other (inside_open (hJ true)) hd hc)
  · obtain ⟨hj, he, hc⟩ :=
      excise_side (hJ true) hC hCA h hAi (hA true) hBi (hB true)
    refine ⟨true, ?_, ?_, ?_⟩
    · intro s
      cases s
      · simpa [replace] using hJ false
      · simpa [replace] using hj
    · simpa [replace, he] using hd.mono_right
        (sdiff_subset : inside (J true) \ filledHull C ⊆ inside (J true))
    · simpa [replace, he, union_comm] using union_sdiff_left (U := inside (J true))
        (disjoint_other (inside_open (hJ false)) hd.symm hc)

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HolePair
