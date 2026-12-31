/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.WindowTraces
public import Bolza.ThetaFamily.Dumbbell.Topology
import Bolza.ThetaFamily.DoubleAtlasClosedSewing
import Mathlib.Topology.LocalAtTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.WindowQuotient

open Set _root_.Topology
open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient ThetaFamily.Dumbbell.Topology
open ThetaFamily.Dumbbell.EndAxes ThetaFamily.Dumbbell.WindowTraces
open ThetaFamily.DoubleAtlasClosedSewing

variable {l : Lengths} {t : Triple} {i : Fin 3} {s r : ℝ}

def sewnWindow (l : Lengths) (t : Triple) (i : Fin 3) (s r : ℝ) : Set (Dumbbell l t) :=
  proj l t '' (window l t i false s r ∪ window l t i true s r)

def windowIncl (e : Bool) (x : window l t i e s r) : sewnWindow l t i s r :=
  ⟨proj l t x.val, ⟨x.val, (by
    cases e
    · exact Or.inl x.property
    · exact Or.inr x.property), rfl⟩⟩

private theorem window_partner {e : Bool} {A : EndAxis l i e} {B : EndAxis l i (!e)}
    (D : EndHalf l t i e A s r) (E : EndHalf l t i (!e) B s r)
    {x y : Representatives l} (hx : x ∈ window l t i e s r) (h : Paired l t x y) :
    y ∈ window l t i (!e) s r := by
  obtain ⟨j, f, u, rfl, rfl⟩ := h
  obtain ⟨hji, hfe⟩ := endPoint_window_address A D hx
  subst j
  subst f
  exact (endPoint_mem_window B E u).mpr ((endPoint_mem_window A D u).mp hx)

theorem sewnWindow_preimage {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r) :
    proj l t ⁻¹' sewnWindow l t i s r =
      window l t i false s r ∪ window l t i true s r := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases (proj_eq_iff x y).mp hxy with rfl | hp
    · exact hx
    · rcases hx with hx | hx
      · exact Or.inr (window_partner D₀ D₁ hx hp)
      · exact Or.inl (window_partner D₁ D₀ hx hp)
  · exact fun h => ⟨y, h, rfl⟩

theorem sewnWindow_open {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r) :
    IsOpen (sewnWindow l t i s r) := by
  apply (proj_quotient l t).isCoinducing.isOpen_preimage.mp
  rw [sewnWindow_preimage D₀ D₁]
  exact window_open.union window_open

private theorem window_injOn {e : Bool} {A : EndAxis l i e} (D : EndHalf l t i e A s r) :
    InjOn (proj l t) (window l t i e s r) := by
  intro x hx y hy h
  rcases (proj_eq_iff x y).mp h with he | ⟨j, f, u, rfl, rfl⟩
  · exact he
  · have hf := (endPoint_window_address A D hx).2
    have hn := (endPoint_window_address A D hy).2
    have hne : (!f) = f := hn.trans hf.symm
    cases f <;> cases hne

theorem window_cross_iff {A₀ : EndAxis l i false}
    (D₀ : EndHalf l t i false A₀ s r)
    (hdisj : Disjoint (window l t i false s r) (window l t i true s r))
    (x : window l t i false s r) (y : window l t i true s r) :
    proj l t x.val = proj l t y.val ↔
      ∃ u : AddCircle (l.val i),
        x.val = endPoint l t i false u ∧ y.val = endPoint l t i true u := by
  constructor
  · intro h
    rcases (proj_eq_iff x.val y.val).mp h with he | ⟨j, f, u, hx, hy⟩
    · exact (disjoint_left.mp hdisj x.property (he.symm ▸ y.property)).elim
    · obtain ⟨hji, hf⟩ := endPoint_window_address A₀ D₀ (hx ▸ x.property)
      subst j
      subst f
      exact ⟨u, hx, hy⟩
  · rintro ⟨u, hx, hy⟩
    rw [hx, hy, glue_eq]

private theorem window_into_preimage_closed {e : Bool}
    (hs : proj l t ⁻¹' sewnWindow l t i s r =
      window l t i e s r ∪ window l t i (!e) s r)
    (hd : Disjoint (window l t i e s r) (window l t i (!e) s r)) :
    IsClosedEmbedding (fun x : window l t i e s r =>
      (⟨x.val, hs.symm ▸ (Or.inl x.property : x.val ∈
        window l t i e s r ∪ window l t i (!e) s r)⟩ :
        ↥(proj l t ⁻¹' sewnWindow l t i s r))) := by
  have hclosed : IsClosed (window l t i (!e) s r)ᶜ := window_open.isClosed_compl
  apply closedEmbedding_into hclosed
  · exact IsEmbedding.subtypeVal
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact disjoint_left.mp hd y.property
    · intro hx
      have h : x.val ∈ window l t i e s r ∪ window l t i (!e) s r := by
        rw [← hs]
        exact x.property
      exact ⟨⟨x.val, h.resolve_right hx⟩, Subtype.ext rfl⟩

theorem windowIncl_closed {A₀ : EndAxis l i false} {A₁ : EndAxis l i true}
    (D₀ : EndHalf l t i false A₀ s r) (D₁ : EndHalf l t i true A₁ s r)
    (hd : Disjoint (window l t i false s r) (window l t i true s r)) (e : Bool) :
    IsClosedEmbedding (windowIncl (l := l) (t := t) (i := i) (s := s) (r := r) e) := by
  have hu := sewnWindow_preimage D₀ D₁
  have hs : proj l t ⁻¹' sewnWindow l t i s r =
      window l t i e s r ∪ window l t i (!e) s r := by
    cases e
    · exact hu
    · exact hu.trans (union_comm _ _)
  have hdisj : Disjoint (window l t i e s r) (window l t i (!e) s r) := by
    cases e
    · exact hd
    · exact hd.symm
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact ((proj_quotient l t).continuous.comp continuous_subtypeVal).subtype_mk _
  · intro x y hxy
    apply Subtype.ext
    have h : proj l t x.val = proj l t y.val := congrArg Subtype.val hxy
    cases e
    · exact window_injOn D₀ x.property y.property h
    · exact window_injOn D₁ x.property y.property h
  · exact ((proj_closedMap l t).restrictPreimage (sewnWindow l t i s r)).comp
      (window_into_preimage_closed hs hdisj).isClosedMap

theorem windowIncl_cover :
    range (windowIncl (l := l) (t := t) (i := i) (s := s) (r := r) false) ∪
      range (windowIncl (l := l) (t := t) (i := i) (s := s) (r := r) true) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨x, hx, he⟩ := z.property
  rcases hx with hx | hx
  · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext he⟩
  · exact Or.inr ⟨⟨x, hx⟩, Subtype.ext he⟩

end Bolza.ThetaFamily.Dumbbell.WindowQuotient
