/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Theta
public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBasic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakRegular.FacePantOrbit

open Set PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic

variable {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l} {h : Hyperelliptic X}

private abbrev cuffs (P : PantsDecomposition X l) := ⋃ i, range (P.curves i).path

private theorem side_avoids_cuffs (b : Bool) : P.side b ⊆ (cuffs P)ᶜ := by
  intro x hx
  have hu : x ∈ P.side false ∪ P.side true := by
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  rwa [P.complement] at hu

/-- An orbit has a representative in the first pant or on a cuff. -/
theorem pant_orbit_surjective {Z : Type*} (f : Z → X.val.carrier)
    (hf : range f = P.side false ∪ (⋃ i, range (P.curves i).path))
    (hs : ∀ b, h.ι '' P.side b = P.side (!b)) : Function.Surjective (project h ∘ f) := by
  have read (z : X.val.carrier) (hz : z ∈ P.side false ∪ cuffs P) :
      ∃ p, f p = z := by
    have hy : z ∈ range f := hf.symm ▸ hz
    exact hy
  intro x
  have hproj : Function.Surjective (project h) := Quotient.mk_surjective
  obtain ⟨z, rfl⟩ := hproj x
  by_cases hc : z ∈ cuffs P
  · obtain ⟨p, hp⟩ := read z (Or.inr hc)
    exact ⟨p, congrArg (project h) hp⟩
  · have hz : z ∈ P.side false ∪ P.side true := by rw [P.complement]; exact hc
    rcases hz with hz | hz
    · obtain ⟨p, hp⟩ := read z (Or.inl hz)
      exact ⟨p, congrArg (project h) hp⟩
    · have he : h.ι z ∈ P.side false := hs true ▸ mem_image_of_mem h.ι hz
      obtain ⟨p, hp⟩ := read (h.ι z) (Or.inl he)
      exact ⟨p, (congrArg (project h) hp).trans (project_ι h z)⟩

/-- Two points of the first closed pant in the same involution orbit
can be related by the involution only on the cuffs. -/
theorem cuff_of_closed_pant_orbit
    (hs : ∀ b, h.ι '' P.side b = P.side (!b))
    {x y : X.val.carrier} (hx : x ∈ P.side false ∪ (⋃ i, range (P.curves i).path))
    (hy : y ∈ P.side false ∪ (⋃ i, range (P.curves i).path)) (he : y = h.ι x) :
    ∃ i, x ∈ range (P.curves i).path := by
  rcases hx with hp | hp
  · have hq₁ : y ∈ P.side true := by
      have hex : h.ι '' P.side false = P.side true := hs false
      rw [he, ← hex]
      exact mem_image_of_mem h.ι hp
    rcases hy with hq₀ | hq₀
    · exact (disjoint_left.mp P.sides_disjoint hq₀ hq₁).elim
    · exact (side_avoids_cuffs true hq₁ hq₀).elim
  · exact mem_iUnion.mp hp

end Bolza.PeakRegular.FacePantOrbit
