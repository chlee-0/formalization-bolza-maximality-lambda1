/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
public import TauCeti.Analysis.Normed.Module.FilledHull

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusHullTransport

open Metric Set TauCeti
open scoped Topology

private theorem boundary_arc_witness {x y : ℂ} {α β : Path x y} (hβ : Function.Injective β)
    (hends : range α ∩ range β = {x, y}) : ∃ w, w ∈ range β ∧ w ∉ range α := by
  let t : unitInterval := ⟨1 / 2, by norm_num⟩
  refine ⟨β t, mem_range_self t, fun h => ?_⟩
  have hp : β t ∈ ({x, y} : Set ℂ) := by
    rw [← hends]
    exact ⟨h, mem_range_self t⟩
  rcases (show β t = x ∨ β t = y by simpa only [mem_insert_iff, mem_singleton_iff] using hp) with h | h
  · have ht : (1 / 2 : ℝ) = 0 := congrArg Subtype.val (hβ (h.trans β.source.symm))
    norm_num at ht
  · have ht : (1 / 2 : ℝ) = 1 := congrArg Subtype.val (hβ (h.trans β.target.symm))
    norm_num at ht

private theorem compact_hull_image {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    {J : Set ℂ} (hJ : IsJordanCurve J) (h : filledHull J ⊆ closedBall 0 1) :
    IsClosed (f '' filledHull J) := by
  have hc := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    hJ.isCompact.isClosed.isClosed_filledHull h
  exact (hc.image_of_continuousOn (hf.mono h)).isClosed

/-- A homeomorphism of the closed disk preserving a boundary arc
transports the filled hull on each labelled side of the cut. -/
theorem image_hull {x y : ℂ} (a b α β : Path x y)
    (ha : a.IsCrosscut (ball (0 : ℂ) 1)) (hb : b.IsCrosscut (ball (0 : ℂ) 1))
    (hiα : Function.Injective α) (hiβ : Function.Injective β)
    (hα : range α ⊆ sphere 0 1) (hβ : range β ⊆ sphere 0 1)
    (hends : range α ∩ range β = {x, y})
    (f : ℂ → ℂ) (hfc : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hfD : f '' closedBall 0 1 = closedBall 0 1) (hfa : f '' range a = range b)
    (hfα : f '' range α = range α) :
    f '' filledHull (range a ∪ range α) = filledHull (range b ∪ range α) := by
  let A := filledHull (range a ∪ range α)
  let B := filledHull (range a ∪ range β)
  have hcover : A ∪ B = closedBall 0 1 :=
    ha.filledHull_union_filledHull_eq_closedBall hiα hiβ hα hβ hends
  have hinter : A ∩ B = range a :=
    ha.filledHull_inter_filledHull_eq_range_of_subset_sphere hiα hiβ hα hβ hends
  have hAs : A ⊆ closedBall 0 1 := by rw [← hcover]; exact subset_union_left
  have hBs : B ⊆ closedBall 0 1 := by rw [← hcover]; exact subset_union_right
  have hcA := compact_hull_image hfc (ha.isJordanCurve_range_union_range_of_subset_sphere hiα hα) hAs
  have hcB := compact_hull_image hfc (ha.isJordanCurve_range_union_range_of_subset_sphere hiβ hβ) hBs
  have hfcov : f '' A ∪ f '' B = closedBall 0 1 := by rw [← image_union, hcover, hfD]
  have hfint : (f '' A) ∩ (f '' B) ⊆ range b := by
    rintro w ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
    have h_eq : v = u := hfi (hBs hv) (hAs hu) hvu
    subst v
    rw [← hfa]
    exact ⟨u, hinter ▸ ⟨hu, hv⟩, rfl⟩
  have haedge : A ∩ sphere 0 1 = range α := ha.filledHull_range_union_range_inter_sphere hα
  have hbedge : B ∩ sphere 0 1 = range β := ha.filledHull_range_union_range_inter_sphere hβ
  obtain ⟨w, hwβ, hwα⟩ := boundary_arc_witness hiβ hends
  have hends' : range β ∩ range α = {x, y} := by rwa [inter_comm]
  obtain ⟨z, hzα, hzβ⟩ := boundary_arc_witness hiα hends'
  have hαA : range α ⊆ A := subset_union_right.trans subset_filledHull
  have hwD : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hβ hwβ)
  have hzD : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hα hzα)
  have hAne : f '' A ≠ closedBall 0 1 := by
    intro he
    have hmem : f w ∈ f '' A := by
      rw [he, ← hfD]
      exact mem_image_of_mem f hwD
    obtain ⟨v, hv, heq⟩ := hmem
    have hvw := hfi (hAs hv) hwD heq
    subst v
    exact hwα (haedge ▸ ⟨hv, hβ hwβ⟩)
  have hBne : f '' B ≠ closedBall 0 1 := by
    intro he
    have hmem : f z ∈ f '' B := by
      rw [he, ← hfD]
      exact mem_image_of_mem f hzD
    obtain ⟨v, hv, heq⟩ := hmem
    have hvz := hfi (hBs hv) hzD heq
    subst v
    exact hzβ (hbedge ▸ ⟨hv, hα hzα⟩)
  rcases hb.eq_filledHull_and_eq_filledHull_or_of_union_eq_closedBall hiα hiβ hα hβ
      hends hcA hcB hfcov hfint hAne hBne with h | h
  · exact h.1
  · have hzA : z ∈ f '' A := by
      have hzimage : z ∈ f '' range α := by rwa [hfα]
      exact (image_mono hαA) hzimage
    have hbad : z ∈ filledHull (range b ∪ range β) ∩ sphere 0 1 :=
      ⟨h.1 ▸ hzA, hα hzα⟩
    rw [hb.filledHull_range_union_range_inter_sphere hβ] at hbad
    exact (hzβ hbad).elim

end Bolza.PaperSkeleton.Straightening.AnnulusHullTransport
