/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorTorusArcs
public import Bolza.PeakMarkedChart.HandleQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorTorusPieces

open Set Topology Function
open Bolza.PeakMarkedChart.HandleQuotient (Pieces)
open HyperellipticQuotientG9SeparatorTorusArcs

abbrev Square := unitInterval × unitInterval

/-- The product torus with the open rectangle between the far arcs removed. -/
def squareTorus : Set (UnitAddCircle × UnitAddCircle) :=
  {p | p.1 ∈ range near ∨ p.2 ∈ range near}

def disk (p : Square) : UnitAddCircle × UnitAddCircle := (near p.1, near p.2)

def first (p : Square) : UnitAddCircle × UnitAddCircle := (near p.1, far p.2)

def second (p : Square) : UnitAddCircle × UnitAddCircle := (far p.2, near p.1)

theorem disk_injective : Injective disk := by
  intro p q h
  exact Prod.ext (near_injective (congrArg Prod.fst h)) (near_injective (congrArg Prod.snd h))

theorem first_injective : Injective first := by
  intro p q h
  exact Prod.ext (near_injective (congrArg Prod.fst h)) (far_injective (congrArg Prod.snd h))

theorem second_injective : Injective second := by
  intro p q h
  exact Prod.ext (near_injective (congrArg Prod.snd h)) (far_injective (congrArg Prod.fst h))

theorem first_eq_disk (p q : Square) :
    first p = disk q ↔ p = q ∧ (p.2 = 0 ∨ p.2 = 1) := by
  change (near p.1, far p.2) = (near q.1, near q.2) ↔ _
  rw [Prod.mk.injEq, near_injective.eq_iff, far_eq_near]
  exact ⟨fun h => ⟨Prod.ext h.1 h.2.1, h.2.2⟩,
    fun h => ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, h.2⟩⟩

theorem second_eq_disk (p q : Square) :
    second p = disk q ↔ p = (q.2, q.1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  change (far p.2, near p.1) = (near q.1, near q.2) ↔ _
  rw [Prod.mk.injEq, near_injective.eq_iff, far_eq_near]
  exact ⟨fun h => ⟨Prod.ext h.2 h.1.1, h.1.2⟩,
    fun h => ⟨⟨congrArg Prod.snd h.1, h.2⟩, congrArg Prod.fst h.1⟩⟩

theorem first_eq_second (p q : Square) :
    first p = second q ↔ p = (q.2, q.1) ∧ (p.2 = 0 ∨ p.2 = 1) ∧ (q.2 = 0 ∨ q.2 = 1) := by
  constructor
  · intro h
    have h₁ := (far_eq_near q.2 p.1).mp ((congrArg Prod.fst h).symm)
    have h₂ := (far_eq_near p.2 q.1).mp (congrArg Prod.snd h)
    exact ⟨Prod.ext h₁.1.symm h₂.1, h₂.2, h₁.2⟩
  · rintro ⟨h, h₁, h₂⟩
    exact Prod.ext
      (((far_eq_near q.2 p.1).mpr ⟨(congrArg Prod.fst h).symm, h₂⟩).symm)
      ((far_eq_near p.2 q.1).mpr ⟨congrArg Prod.snd h, h₁⟩)

theorem point_mem (p : Pieces) : Sum.elim disk (Sum.elim first second) p ∈ squareTorus := by
  rcases p with w | (w | w)
  · exact Or.inl (mem_range_self w.1)
  · exact Or.inl (mem_range_self w.1)
  · exact Or.inr (mem_range_self w.1)

/-- The disk and the two complementary rectangles in the product torus. -/
def modelPoint : C(Pieces, squareTorus) :=
  ⟨fun p => ⟨Sum.elim disk (Sum.elim first second) p, point_mem p⟩,
    (((near_continuous.comp continuous_fst).prodMk (near_continuous.comp continuous_snd)).sumElim
      (((near_continuous.comp continuous_fst).prodMk (far_continuous.comp continuous_snd)).sumElim
       ((far_continuous.comp continuous_snd).prodMk (near_continuous.comp continuous_fst)))).subtype_mk _⟩

theorem modelPoint_surjective : Surjective modelPoint := by
  rintro ⟨⟨x,y⟩, hxy⟩
  change x ∈ range near ∨ y ∈ range near at hxy
  rcases hxy with hx | hy
  · obtain ⟨s, hs⟩ := hx
    have h : y ∈ range near ∪ range far := arcs_cover.symm ▸ mem_univ y
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨Sum.inl (s,t), Subtype.ext (Prod.ext hs ht)⟩
    · exact ⟨Sum.inr (Sum.inl (s,t)), Subtype.ext (Prod.ext hs ht)⟩
  · obtain ⟨s, hs⟩ := hy
    have h : x ∈ range near ∪ range far := arcs_cover.symm ▸ mem_univ x
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨Sum.inl (t,s), Subtype.ext (Prod.ext ht hs)⟩
    · exact ⟨Sum.inr (Sum.inr (s,t)), Subtype.ext (Prod.ext ht hs)⟩

/-- The omitted points are exactly the product of the two open far arcs. -/
theorem complement_squareTorus :
    squareTorusᶜ = (far '' {t | (0 : unitInterval) < t ∧ t < 1}) ×ˢ
      (far '' {t | (0 : unitInterval) < t ∧ t < 1}) := by
  have hm (x : UnitAddCircle) :
      x ∉ range near ↔ x ∈ far '' {t | (0 : unitInterval) < t ∧ t < 1} := by
    constructor
    · intro hx
      have hy : x ∈ range near ∪ range far := arcs_cover.symm ▸ mem_univ x
      rcases hy with hy | ⟨t, rfl⟩
      · exact (hx hy).elim
      have he : ¬ (t = 0 ∨ t = 1) := by
        intro h
        exact hx ⟨t, ((far_eq_near t t).mpr ⟨rfl, h⟩).symm⟩
      exact ⟨t, ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1)
        (fun h => he (Or.inl h.symm)),
        lt_of_le_of_ne (show t ≤ (1 : unitInterval) from t.property.2)
          (fun h => he (Or.inr h))⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩ ⟨u, hu⟩
      rcases ((far_eq_near t u).mp hu.symm).2 with h | h
      · exact ht.1.ne h.symm
      · exact ht.2.ne h
  ext ⟨x,y⟩
  change (¬ (x ∈ range near ∨ y ∈ range near)) ↔ _
  exact not_or.trans (and_congr (hm x) (hm y))

end Bolza.HyperellipticQuotientG9SeparatorTorusPieces
