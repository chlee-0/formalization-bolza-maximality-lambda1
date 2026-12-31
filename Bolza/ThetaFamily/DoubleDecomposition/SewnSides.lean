/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.DoubleDecomposition.PantsInterior
public import Bolza.ThetaFamily.DoubleAtlasSewingDomain
public import Bolza.HyperbolicPants.PantsHomeomorphism

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleDecomposition.SewnSides

open Set Topology
open HyperbolicPolygons.Hexagon
open PaperSkeleton.Theta (pantsRegion)
open ThetaFamily.CuffCircle ThetaFamily.Double ThetaFamily.DoubleTopology
open ThetaFamily.DoubleAtlasSewingDomain
open ThetaFamily.DoubleDecomposition.PantsInterior

variable (H : RightAngledHexagon) (t : Fin 3 → ℝ)

def sewnCuff (i : Fin 3) : Set (Double H t) := range (incl H t false ∘ cuffParam H i)

def sewnCuffs : Set (Double H t) := ⋃ i, sewnCuff H t i

def sewnSide (b : Bool) : Set (Double H t) := incl H t b '' (pantsCuffs H)ᶜ

/-- Both copies have the same labelled cuff image in the sewn double. -/
theorem incl_cuff_mem (b : Bool) (i : Fin 3) (s : AddCircle (period H i)) :
    incl H t b (cuffParam H i s) ∈ sewnCuff H t i := by
  cases b
  · exact mem_range_self s
  · refine ⟨ThetaFamily.Fold.fold (period H i) (t i) s, ?_⟩
    change incl H t false (cuffParam H i (ThetaFamily.Fold.fold (period H i) (t i) s)) =
      incl H t true (cuffParam H i s)
    exact ((incl_eq_iff H t true false _ _).mpr
      (Or.inr ⟨by simp, i, s, rfl, rfl⟩)).symm

theorem incl_mem_sewnCuffs (b : Bool) (p : HyperbolicPants.Gluing.Pants H) :
    incl H t b p ∈ sewnCuffs H t ↔ p ∈ pantsCuffs H := by
  constructor
  · intro h
    obtain ⟨i, s, hs⟩ := mem_iUnion.mp h
    have he : incl H t b p = incl H t false (cuffParam H i s) := hs.symm
    rcases (incl_eq_iff H t b false _ _).mp he with ⟨_, rfl⟩ | ⟨_, j, u, rfl, _⟩
    · exact mem_iUnion.mpr ⟨i, mem_range_self s⟩
    · exact mem_iUnion.mpr ⟨j, mem_range_self u⟩
  · rintro h
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i, incl_cuff_mem H t b i s⟩

theorem sewnSide_open (b : Bool) : IsOpen (sewnSide H t b) := by
  let U : Bool → Set (HyperbolicPants.Gluing.Pants H) :=
    fun c => if c = b then (pantsCuffs H)ᶜ else ∅
  have hU (c : Bool) : IsOpen (U c) := by
    by_cases h : c = b
    · simpa [U, h] using (pantsCuffs_closed H).isOpen_compl
    · simp [U, h]
  have hglue (i : Fin 3) (s : AddCircle (period H i)) :
      cuffParam H i s ∈ U false ↔ paired H t i s ∈ U true := by
    have h₀ : cuffParam H i s ∈ pantsCuffs H := mem_iUnion.mpr ⟨i, mem_range_self s⟩
    have h₁ : paired H t i s ∈ pantsCuffs H := mem_iUnion.mpr ⟨i, mem_range_self _⟩
    cases b <;> simp [U, h₀, h₁]
  have ho := sewnDomain_open (H := H) (t := t) hU hglue
  cases b <;> simpa [U, sewnDomain, sewnSide] using ho

theorem sewnSide_connected (b : Bool) : IsConnected (sewnSide H t b) :=
  (pantsOpen_connected H).image _ (incl_continuous H t b).continuousOn

theorem incl_mem_sewnSide (b c : Bool) (p : HyperbolicPants.Gluing.Pants H) :
    incl H t b p ∈ sewnSide H t c ↔ b = c ∧ p ∈ (pantsCuffs H)ᶜ := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases (incl_eq_iff H t c b _ _).mp h with ⟨rfl, rfl⟩ | ⟨_, i, s, rfl, _⟩
    · exact ⟨rfl, hq⟩
    · exact (hq (mem_iUnion.mpr ⟨i, mem_range_self s⟩)).elim
  · rintro ⟨rfl, hp⟩
    exact ⟨p, hp, rfl⟩

theorem sewnSides_disjoint : Disjoint (sewnSide H t false) (sewnSide H t true) := by
  apply disjoint_left.mpr
  rintro _ ⟨p, _, rfl⟩ hp
  exact Bool.false_ne_true ((incl_mem_sewnSide H t false true p).mp hp).1

theorem sewnSides_complement :
    sewnSide H t false ∪ sewnSide H t true = (sewnCuffs H t)ᶜ := by
  ext x
  obtain ⟨⟨b, p⟩, rfl⟩ := (proj_quotient H t).surjective x
  change incl H t b p ∈ sewnSide H t false ∪ sewnSide H t true ↔
    incl H t b p ∈ (sewnCuffs H t)ᶜ
  simp only [mem_union, mem_compl_iff, incl_mem_sewnSide, incl_mem_sewnCuffs]
  cases b <;> simp

theorem closure_sewnSide (b : Bool) : closure (sewnSide H t b) = range (incl H t b) := by
  rw [sewnSide, (incl_closedEmbedding H t b).closure_image_eq,
    (pantsOpen_dense H).closure_eq, image_univ]

theorem frontier_sewnSide (b : Bool) : frontier (sewnSide H t b) = sewnCuffs H t := by
  rw [frontier, (sewnSide_open H t b).interior_eq, closure_sewnSide]
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    apply (incl_mem_sewnCuffs H t b p).mpr
    by_contra h
    exact hp ⟨p, h, rfl⟩
  · intro hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hx
    have he : incl H t false (cuffParam H i s) =
        incl H t true (paired H t i s) := glue_eq H t i s
    cases b
    · exact ⟨mem_range_self _, fun hp =>
        ((incl_mem_sewnSide H t false false _).mp hp).2 (mem_iUnion.mpr ⟨i, mem_range_self s⟩)⟩
    · rw [Function.comp_apply, he]
      exact ⟨mem_range_self _, fun hp =>
        ((incl_mem_sewnSide H t true true _).mp hp).2
          (mem_iUnion.mpr ⟨i, mem_range_self _⟩)⟩

theorem sewnSide_closure_pants (b : Bool) :
    Nonempty (closure (sewnSide H t b) ≃ₜ pantsRegion) := by
  rw [closure_sewnSide]
  obtain ⟨e⟩ := HyperbolicPants.PantsHomeomorphism.pants_homeomorph H
  exact ⟨(incl_closedEmbedding H t b).isEmbedding.toHomeomorph.symm.trans e⟩

end Bolza.ThetaFamily.DoubleDecomposition.SewnSides
