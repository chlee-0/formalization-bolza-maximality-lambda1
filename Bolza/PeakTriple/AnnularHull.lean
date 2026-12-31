/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularJordan

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.AnnularHull

open Set TauCeti AnnularCut AnnularJordan
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

/-- The inner arc used on the first sector is complementary to the one
used on the second sector. -/
def rimChoice (i s : Bool) : Bool := if s then i else !i

def sectorRim (P : Cut) (i s : Bool) : Set ℂ := walk P s (rimChoice i s)

def closedAnnulus (P : Cut) : Set ℂ := filledHull P.outer \ inside P.inner

private theorem banks_subset_annulus (P : Cut) : banks P ⊆ closedAnnulus P := by
  intro z hz
  have hA (h : z ∈ inside P.outer \ filledHull P.inner) : z ∈ closedAnnulus P :=
    ⟨h.1.1, fun hi => h.2 hi.1⟩
  have ho (h : z ∈ P.outer) : z ∈ closedAnnulus P :=
    ⟨subset_filledHull h, fun hi => (P.nested hi.1).2 h⟩
  have hi (h : z ∈ P.inner) : z ∈ closedAnnulus P :=
    ⟨(P.nested (subset_filledHull h)).1, fun hz' => hz'.2 h⟩
  rcases hz with h | h
  · rcases P.first.range_cases h with h | rfl | rfl
    · exact hA h
    · exact ho P.outerArcs.source_mem
    · exact hi P.innerArcs.source_mem
  · rcases P.second.range_cases h with h | rfl | rfl
    · exact hA h
    · exact hi P.innerArcs.target_mem
    · exact ho P.outerArcs.target_mem

private theorem union_walks {T : Type*} (B I₀ I₁ O₀ O₁ : Set T) :
    ((B ∪ I₀) ∪ O₀) ∪ ((B ∪ I₁) ∪ O₁) = B ∪ ((O₀ ∪ O₁) ∪ (I₀ ∪ I₁)) := by
  ext z
  constructor
  · rintro (((h | h) | h) | ((h | h) | h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr h))
  · rintro (h | (h | h) | (h | h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr h))

private theorem rim_union (P : Cut) (i : Bool) :
    sectorRim P i false ∪ sectorRim P i true = banks P ∪ (P.outer ∪ P.inner) := by
  cases i
  · calc
      _ = banks P ∪ ((range (P.outerArcs.arc false) ∪ range (P.outerArcs.arc true)) ∪
          (range (P.innerArcs.arc true) ∪ range (P.innerArcs.arc false))) := union_walks _ _ _ _ _
      _ = _ := by rw [P.outerArcs.union_eq, union_comm (range (P.innerArcs.arc true)), P.innerArcs.union_eq]
  · calc
      _ = banks P ∪ ((range (P.outerArcs.arc false) ∪ range (P.outerArcs.arc true)) ∪
          (range (P.innerArcs.arc false) ∪ range (P.innerArcs.arc true))) := union_walks _ _ _ _ _
      _ = _ := by rw [P.outerArcs.union_eq, P.innerArcs.union_eq]

private theorem rim_inter (P : Cut) (i : Bool) :
    sectorRim P i false ∩ sectorRim P i true = banks P := by
  have h₀ : range (P.outerArcs.arc false) ∩ range (P.outerArcs.arc true) ⊆ banks P := by
    rw [P.outerArcs.inter_eq]
    rintro _ (rfl | rfl)
    · exact Or.inl P.first.path.source_mem_range
    · exact Or.inr P.second.path.target_mem_range
  have h₁ : range (P.innerArcs.arc (rimChoice i false)) ∩
      range (P.innerArcs.arc (rimChoice i true)) ⊆ banks P := by
    have he : range (P.innerArcs.arc (rimChoice i false)) ∩
        range (P.innerArcs.arc (rimChoice i true)) = {P.x₁, P.y₁} := by
      cases i
      · exact (inter_comm _ _).trans P.innerArcs.inter_eq
      · exact P.innerArcs.inter_eq
    rw [he]
    rintro _ (rfl | rfl)
    · exact Or.inl P.first.path.target_mem_range
    · exact Or.inr P.second.path.source_mem_range
  apply Subset.antisymm
  · intro z hz
    have hne (s t : Bool) (h : z ∈ range (P.outerArcs.arc s))
        (h' : z ∈ range (P.innerArcs.arc t)) : False :=
      Set.disjoint_left.mp (rims_disjoint P) (P.outerArcs.range_subset s h) (P.innerArcs.range_subset t h')
    rcases hz.1 with (hb | hinner) | houter
    · exact hb
    · rcases hz.2 with (hb | hinner') | houter'
      · exact hb
      · exact h₁ ⟨hinner, hinner'⟩
      · exact (hne true (rimChoice i false) houter' hinner).elim
    · rcases hz.2 with (hb | hinner') | houter'
      · exact hb
      · exact (hne false (rimChoice i true) houter hinner').elim
      · exact h₀ ⟨houter, houter'⟩
  · exact fun _ h => ⟨Or.inl (Or.inl h), Or.inl (Or.inl h)⟩

private theorem annulus_cover (P : Cut) :
    (((inside P.outer \ filledHull P.inner) \ banks P) ∪
      (banks P ∪ (P.outer ∪ P.inner))) = closedAnnulus P := by
  ext z
  constructor
  · rintro (h | h | h | h)
    · exact ⟨h.1.1.1, fun hi => h.1.2 hi.1⟩
    · exact banks_subset_annulus P h
    · exact ⟨subset_filledHull h, fun hi => (P.nested hi.1).2 h⟩
    · exact ⟨(P.nested (subset_filledHull h)).1, fun hi => hi.2 h⟩
  · intro hz
    by_cases ho : z ∈ P.outer
    · exact Or.inr (Or.inr (Or.inl ho))
    by_cases hi : z ∈ filledHull P.inner
    · by_cases hr : z ∈ P.inner
      · exact Or.inr (Or.inr (Or.inr hr))
      · exact (hz.2 ⟨hi, hr⟩).elim
    by_cases hb : z ∈ banks P
    · exact Or.inr (Or.inl hb)
    · exact Or.inl ⟨⟨⟨hz.1, ho⟩, hi⟩, hb⟩

private theorem filledHull_union_rim {J : Set ℂ} : filledHull J = inside J ∪ J := by
  ext z
  constructor
  · intro hz
    by_cases h : z ∈ J
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  · rintro (hz | hz)
    · exact hz.1
    · exact subset_filledHull hz

/-- The chamber closures are Jordan disks with the indicated four-edge
rims. They cover the closed annulus and share just the two banks. -/
theorem closed_sectors (P : Cut) :
    ∃ i : Bool,
      let J₀ := sectorRim P i false
      let J₁ := sectorRim P i true
      (∀ s, IsJordanCurve (sectorRim P i s)) ∧
        filledHull J₀ ∪ filledHull J₁ = closedAnnulus P ∧
        filledHull J₀ ∩ filledHull J₁ = banks P ∧
        (∀ s, filledHull (sectorRim P i s) ∩ P.outer = range (P.outerArcs.arc s)) ∧
        (∀ s, filledHull (sectorRim P i s) ∩ P.inner = range (P.innerArcs.arc (rimChoice i s))) := by
  obtain ⟨i, h₀, h₁, hd, hu⟩ := split_annulus P
  let J₀ := sectorRim P i false
  let J₁ := sectorRim P i true
  change IsJordanCurve J₀ at h₀
  change IsJordanCurve J₁ at h₁
  change Disjoint (inside J₀) (inside J₁) at hd
  change inside J₀ ∪ inside J₁ = _ at hu
  have hinside (s : Bool) : inside (sectorRim P i s) ⊆ inside P.outer \ filledHull P.inner := by
    have hs : inside (sectorRim P i s) ⊆ inside J₀ ∪ inside J₁ := by
      cases s
      · exact subset_union_left
      · exact subset_union_right
    rw [hu] at hs
    exact hs.trans sdiff_subset
  refine ⟨i, (fun s => by cases s; exact h₀; exact h₁), ?_, ?_, ?_, ?_⟩
  · change filledHull J₀ ∪ filledHull J₁ = _
    rw [filledHull_union_rim (J := J₀), filledHull_union_rim (J := J₁)]
    calc
      _ = (inside J₀ ∪ inside J₁) ∪ (J₀ ∪ J₁) := by ac_rfl
      _ = _ := (congrArg₂ Set.union hu (rim_union P i)).trans (annulus_cover P)
  · change filledHull J₀ ∩ filledHull J₁ = _
    have h₀₁ : filledHull J₀ ⊆ (inside J₁)ᶜ := by
      rw [← h₀.closure_filledHull_sdiff]
      exact closure_minimal (fun _ h h' => Set.disjoint_left.mp hd h h') (inside_open h₁).isClosed_compl
    have h₁₀ : filledHull J₁ ⊆ (inside J₀)ᶜ := by
      rw [← h₁.closure_filledHull_sdiff]
      exact closure_minimal (fun _ h h' => Set.disjoint_left.mp hd h' h) (inside_open h₀).isClosed_compl
    rw [← rim_inter P i]
    apply Subset.antisymm
    · intro z hz
      exact ⟨Classical.byContradiction fun hn => h₁₀ hz.2 ⟨hz.1, hn⟩,
        Classical.byContradiction fun hn => h₀₁ hz.1 ⟨hz.2, hn⟩⟩
    · exact inter_subset_inter subset_filledHull subset_filledHull
  · intro s
    have hd₀ : Disjoint (inside (sectorRim P i s)) P.outer :=
      Set.disjoint_left.mpr fun _ h h' => (hinside s h).1.2 h'
    rw [filledHull_union_rim, union_inter_distrib_right, hd₀.inter_eq, empty_union]
    exact walk_inter_outer P s (rimChoice i s)
  · intro s
    have hd₁ : Disjoint (inside (sectorRim P i s)) P.inner :=
      Set.disjoint_left.mpr fun _ h h' => (hinside s h).2 (subset_filledHull h')
    rw [filledHull_union_rim, union_inter_distrib_right, hd₁.inter_eq, empty_union]
    exact walk_inter_inner P s (rimChoice i s)

end Bolza.PeakTriple.AnnularHull
