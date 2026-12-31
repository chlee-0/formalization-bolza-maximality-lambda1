/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.Distance
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.CutSideTopology

open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinPartFermi Distance Set Metric Topology

/-- A continuous connected piece avoiding the cut remains on one side. -/
theorem mapsTo_one_side {X : Surface} (c : BalancedCut X)
    {α : Type*} [TopologicalSpace α] (S : Set α) (hS : IsPreconnected S)
    (f : α → X.carrier) (hf : Continuous f)
    (hcut : ∀ p ∈ S, f p ∉ cutSet c) :
    ∃ b : Bool, MapsTo f S (c.side b) := by
  have hs : S ⊆ f ⁻¹' c.side false ∪ f ⁻¹' c.side true := by
    intro p hp
    change f p ∈ c.side false ∪ c.side true
    rw [c.complement]
    exact hcut p hp
  have hd : Disjoint (f ⁻¹' c.side false) (f ⁻¹' c.side true) :=
    Set.disjoint_left.mpr (fun _ h₀ h₁ => Set.disjoint_left.mp c.sides_disjoint h₀ h₁)
  rcases hS.subset_or_subset ((c.openSide false).preimage hf)
    ((c.openSide true).preimage hf) hd hs with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem sides_eq_of_mem {X : Surface} (c : BalancedCut X) {b k : Bool} {x : X.carrier}
    (hb : x ∈ c.side b) (hk : x ∈ c.side k) : b = k := by
  cases b <;> cases k
  · rfl
  · exact False.elim (Set.disjoint_left.mp c.sides_disjoint hb hk)
  · exact False.elim (Set.disjoint_left.mp c.sides_disjoint hk hb)
  · rfl

private theorem ball_axis_iff (r t δ : ℝ) (p : Plane) :
    p ∈ ball (r, t) δ ↔ p.1 ∈ ball r δ ∧ p.2 ∈ ball t δ := by
  simp only [← ball_prod_same, mem_prod]

private theorem ball_zero (δ : ℝ) : ball (0 : ℝ) δ = Ioo (-δ) δ := by
  rw [Real.ball_eq_Ioo, zero_sub, zero_add]

private theorem side_meets_axis_ball {X : Surface} (c : BalancedCut X)
    (f : Plane → X.carrier) (ho : IsOpenMap f) (t δ : ℝ) (hδ : 0 < δ)
    (haxis : ∀ p ∈ ball ((0 : ℝ), t) δ, f p ∈ cutSet c ↔ p.1 = 0) (k : Bool) :
    ∃ p ∈ ball ((0 : ℝ), t) δ, f p ∈ c.side k := by
  have ht : (0, t) ∈ ball ((0 : ℝ), t) δ := mem_ball_self hδ
  have htCut : f (0, t) ∈ cutSet c := (haxis _ ht).mpr rfl
  have htFrontier : f (0, t) ∈ frontier (c.side k) := by
    rw [c.boundsEachSide]
    exact htCut
  obtain ⟨_, ⟨p, hp, rfl⟩, hside⟩ := mem_closure_iff_nhds.mp
    (frontier_subset_closure htFrontier) _
    ((ho _ isOpen_ball).mem_nhds (mem_image_of_mem _ ht))
  exact ⟨p, hp, hside⟩

private theorem local_half_labels {X : Surface} (c : BalancedCut X)
    (f : Plane → X.carrier) (hf : Continuous f) (ho : IsOpenMap f)
    (t δ : ℝ) (hδ : 0 < δ)
    (haxis : ∀ p ∈ ball ((0 : ℝ), t) δ, f p ∈ cutSet c ↔ p.1 = 0) :
    ∃ k : Bool,
      MapsTo f (Ioo 0 δ ×ˢ ball t δ) (c.side k) ∧
      MapsTo f (Ioo (-δ) 0 ×ˢ ball t δ) (c.side (!k)) := by
  let P := Ioo 0 δ ×ˢ ball t δ
  let N := Ioo (-δ) 0 ×ˢ ball t δ
  have hball : IsPreconnected (ball t δ) := by rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo
  have hP : ∀ p ∈ P, f p ∉ cutSet c := by
    intro p hp
    have hp' : p ∈ ball ((0 : ℝ), t) δ := (ball_axis_iff 0 t δ p).mpr
      ⟨by rw [ball_zero]; exact ⟨(neg_neg_of_pos hδ).trans hp.1.1, hp.1.2⟩, hp.2⟩
    exact fun hc => hp.1.1.ne' ((haxis p hp').mp hc)
  have hN : ∀ p ∈ N, f p ∉ cutSet c := by
    intro p hp
    have hp' : p ∈ ball ((0 : ℝ), t) δ := (ball_axis_iff 0 t δ p).mpr
      ⟨by rw [ball_zero]; exact ⟨hp.1.1, hp.1.2.trans hδ⟩, hp.2⟩
    exact fun hc => hp.1.2.ne ((haxis p hp').mp hc)
  obtain ⟨k, hk⟩ := mapsTo_one_side c P (isPreconnected_Ioo.prod hball) f hf hP
  obtain ⟨j, hj⟩ := mapsTo_one_side c N (isPreconnected_Ioo.prod hball) f hf hN
  obtain ⟨p, hp, hside⟩ := side_meets_axis_ball c f ho t δ hδ haxis (!k)
  have hp₀ : p.1 ≠ 0 := by
    intro h
    have hc := (haxis p hp).mpr h
    have hs : f p ∈ c.side false ∪ c.side true := by
      cases k
      · exact Or.inr hside
      · exact Or.inl hside
    rw [c.complement] at hs
    exact hs hc
  have hp' := (ball_axis_iff 0 t δ p).mp hp
  have hr : p.1 ∈ Ioo (-δ) δ := ball_zero δ ▸ hp'.1
  rcases lt_or_gt_of_ne hp₀ with hn | hpPos
  · have heq : j = !k := sides_eq_of_mem c (hj ⟨⟨hr.1, hn⟩, hp'.2⟩) hside
    exact ⟨k, hk, heq ▸ hj⟩
  · have heq : k = !k := sides_eq_of_mem c (hk ⟨⟨hpPos, hr.2⟩, hp'.2⟩) hside
    cases k <;> simp at heq

private def PositiveSide {X : Surface} (c : BalancedCut X) (f : Plane → X.carrier)
    (b : Bool) (t : ℝ) : Prop :=
  ∃ δ > 0, ∀ r ∈ Ioo 0 δ, f (r, t) ∈ c.side b

private theorem positiveSide_unique {X : Surface} (c : BalancedCut X)
    (f : Plane → X.carrier) (t : ℝ) {b k : Bool}
    (hb : PositiveSide c f b t) (hk : PositiveSide c f k t) : b = k := by
  obtain ⟨δ, hδ, h⟩ := hb
  obtain ⟨ε, hε, h'⟩ := hk
  let r := min δ ε / 2
  have hr : 0 < r := half_pos (lt_min hδ hε)
  have hr' : r < min δ ε := half_lt_self (lt_min hδ hε)
  exact sides_eq_of_mem c (h r ⟨hr, hr'.trans_le (min_le_left _ _)⟩)
    (h' r ⟨hr, hr'.trans_le (min_le_right _ _)⟩)

private theorem open_positiveSide {X : Surface} (c : BalancedCut X)
    (f : Plane → X.carrier) (hf : Continuous f) (ho : IsOpenMap f)
    (haxis : ∀ t : ℝ, ∃ δ > 0, ∀ p ∈ ball ((0 : ℝ), t) δ,
      f p ∈ cutSet c ↔ p.1 = 0) (b : Bool) :
    IsOpen {t | PositiveSide c f b t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨δ, hδ, hcut⟩ := haxis t
  obtain ⟨k, hpos, _⟩ := local_half_labels c f hf ho t δ hδ hcut
  have hb (u : ℝ) (hu : u ∈ ball t δ) : PositiveSide c f k u :=
    ⟨δ, hδ, fun r hr => hpos (show (r, u) ∈ Ioo 0 δ ×ˢ ball t δ from ⟨hr, hu⟩)⟩
  have he := positiveSide_unique c f t (hb t (mem_ball_self hδ)) ht
  exact Filter.mem_of_superset (ball_mem_nhds t hδ) (fun u hu => he ▸ hb u hu)

/-- Both local half-strips have fixed, opposite labels along the entire
lifted cuff. The labels come from the two fronts of the balanced cut. -/
theorem coherent_half_labels {X : Surface} (c : BalancedCut X)
    (f : Plane → X.carrier) (hf : Continuous f) (ho : IsOpenMap f)
    (haxis : ∀ t : ℝ, ∃ δ > 0, ∀ p ∈ ball ((0 : ℝ), t) δ,
      f p ∈ cutSet c ↔ p.1 = 0) :
    ∃ k : Bool, ∀ t : ℝ, ∃ δ > 0,
      (∀ r ∈ Ioo 0 δ, f (r, t) ∈ c.side k) ∧
      (∀ r ∈ Ioo (-δ) 0, f (r, t) ∈ c.side (!k)) := by
  have hlocal (t : ℝ) : ∃ k : Bool, ∃ δ > 0,
      (∀ r ∈ Ioo 0 δ, f (r, t) ∈ c.side k) ∧
      (∀ r ∈ Ioo (-δ) 0, f (r, t) ∈ c.side (!k)) := by
    obtain ⟨δ, hδ, hcut⟩ := haxis t
    obtain ⟨k, hpos, hneg⟩ := local_half_labels c f hf ho t δ hδ hcut
    exact ⟨k, δ, hδ, fun _ hr => hpos ⟨hr, mem_ball_self hδ⟩,
      fun _ hr => hneg ⟨hr, mem_ball_self hδ⟩⟩
  obtain ⟨k, δ, hδ, hk, _⟩ := hlocal 0
  let S := {t | PositiveSide c f k t}
  have hcomp : Sᶜ = {t | PositiveSide c f (!k) t} := by
    ext t
    change (¬PositiveSide c f k t) ↔ PositiveSide c f (!k) t
    constructor
    · intro hn
      obtain ⟨j, ε, hε, hj, _⟩ := hlocal t
      have hp : PositiveSide c f j t := ⟨ε, hε, hj⟩
      have hne : j ≠ k := fun he => hn (he ▸ hp)
      have he : j = !k := by cases j <;> cases k <;> simp_all
      exact he ▸ hp
    · intro hn hp
      have he := positiveSide_unique c f t hp hn
      cases k <;> simp at he
  have hc : IsClopen S := ⟨isOpen_compl_iff.mp
    (hcomp.symm ▸ open_positiveSide c f hf ho haxis (!k)),
    open_positiveSide c f hf ho haxis k⟩
  have hS := hc.eq_univ ⟨0, δ, hδ, hk⟩
  refine ⟨k, fun t => ?_⟩
  obtain ⟨j, ε, hε, hj, hj'⟩ := hlocal t
  have ht : t ∈ S := by rw [hS]; exact mem_univ t
  have he := positiveSide_unique c f t ⟨ε, hε, hj⟩ ht
  exact ⟨ε, hε, he ▸ hj, he ▸ hj'⟩

end Bolza.ThinBalancedCut.CutSideTopology
