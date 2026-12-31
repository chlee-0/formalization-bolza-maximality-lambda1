/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleTopology
public import Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasSewingDomain

open Set Topology
open HyperbolicPolygons.Hexagon HyperbolicPants.Gluing
open ThetaFamily.Double ThetaFamily.DoubleTopology ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasClosedSewing

variable {H : RightAngledHexagon} {t : Fin 3 → ℝ}

def sewnDomain (H : RightAngledHexagon) (t : Fin 3 → ℝ) (U : Bool → Set (Pants H)) :
    Set (Double H t) :=
  incl H t false '' U false ∪ incl H t true '' U true

private theorem incl_same (b : Bool) {p q : Pants H}
    (h : incl H t b p = incl H t b q) : p = q :=
  (incl_closedEmbedding H t b).injective h

private theorem incl_cross {p q : Pants H} (h : incl H t false p = incl H t true q) :
    Cross H t p q := by
  rcases (incl_eq_iff H t false true p q).mp h with hsame | hdiff
  · exact (Bool.false_ne_true hsame.1).elim
  · exact hdiff.2

/-- Relative openings on two pants copies give an open set of the double
when membership agrees on each cuff pairing. -/
theorem incl_mem_sewnDomain {U : Bool → Set (Pants H)}
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (b : Bool) (p : Pants H) : incl H t b p ∈ sewnDomain H t U ↔ p ∈ U b := by
  cases b
  · constructor
    · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
      · exact incl_same false he ▸ hq
      · obtain ⟨i, s, rfl, rfl⟩ := incl_cross he.symm
        exact (hglue i s).mpr hq
    · intro hp
      exact Or.inl ⟨p, hp, rfl⟩
  · constructor
    · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
      · obtain ⟨i, s, rfl, rfl⟩ := incl_cross he
        exact (hglue i s).mp hq
      · exact incl_same true he ▸ hq
    · intro hp
      exact Or.inr ⟨p, hp, rfl⟩

theorem sewnDomain_open {U : Bool → Set (Pants H)} (hopen : ∀ b, IsOpen (U b))
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true) :
    IsOpen (sewnDomain H t U) := by
  have hcompl : (sewnDomain H t U)ᶜ = sewnDomain H t (fun b => (U b)ᶜ) := by
    have hglue' : ∀ i s, cuffParam H i s ∈ (U false)ᶜ ↔ paired H t i s ∈ (U true)ᶜ :=
      fun i s => not_congr (hglue i s)
    ext x
    obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
    change (¬ incl H t b p ∈ sewnDomain H t U) ↔
      incl H t b p ∈ sewnDomain H t (fun b => (U b)ᶜ)
    rw [incl_mem_sewnDomain hglue, incl_mem_sewnDomain hglue']
    rfl
  have hclosed : IsClosed (sewnDomain H t U)ᶜ := by
    rw [hcompl]
    exact ((incl_closedEmbedding H t false).isClosedMap _ (hopen false).isClosed_compl).union
      ((incl_closedEmbedding H t true).isClosedMap _ (hopen true).isClosed_compl)
  simpa only [compl_compl] using hclosed.isOpen_compl

def sewnIncl (U : Bool → Set (Pants H))
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (b : Bool) (p : U b) : sewnDomain H t U :=
  ⟨incl H t b p.val, (incl_mem_sewnDomain hglue b p.val).mpr p.property⟩

theorem sewnIncl_closed {U : Bool → Set (Pants H)}
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true)
    (b : Bool) : IsClosedEmbedding (sewnIncl U hglue b) := by
  apply closedEmbedding_into (incl_closedEmbedding H t b).isClosed_range
  · exact (incl_closedEmbedding H t b).isEmbedding.comp IsEmbedding.subtypeVal
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, rfl⟩
    · rintro ⟨p, hp⟩
      have hx : p ∈ U b := (incl_mem_sewnDomain hglue b p).mp (hp.symm ▸ z.property)
      exact ⟨⟨p, hx⟩, Subtype.ext hp⟩

theorem sewnIncl_cover {U : Bool → Set (Pants H)}
    (hglue : ∀ i s, cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true) :
    range (sewnIncl U hglue false) ∪ range (sewnIncl U hglue true) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases z.property with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
  · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext he⟩
  · exact Or.inr ⟨⟨y, hy⟩, Subtype.ext he⟩

end Bolza.ThetaFamily.DoubleAtlasSewingDomain
