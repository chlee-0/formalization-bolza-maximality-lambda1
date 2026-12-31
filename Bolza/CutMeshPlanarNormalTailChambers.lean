/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalDiskChambers
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalTailChambers

open Set Metric Topology CutMeshPlanarNormalDiskChambers

theorem preconnected_patch_reaches_chamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) {A : Set ℂ} (hA : IsPreconnected A)
    (hsub : A ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i))
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ closure A)
    {s : ι → Bool} (hs : y ∈ closure (strictChamber p q r s)) :
    x ∈ strictChamber p q r s := by
  obtain ⟨t, ht⟩ := connectedComponentIn_eq_strictChamber p q r hr (hsub hx)
  have hAt : A ⊆ strictChamber p q r t := by
    rw [← ht]
    exact hA.subset_connectedComponentIn hx hsub
  have hts : t = s := by
    by_contra ht'
    exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr ht') (closure_mono hAt hy) hs
  rw [hts] at hAt
  exact hAt hx

private theorem real_tail_reaches_chamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (f : ℝ → ℂ) (hf : Continuous f) {A : Set ℝ} (hA : IsPreconnected A)
    (hsub : f '' A ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i))
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ closure A)
    {s : ι → Bool} (hs : f y ∈ closure (strictChamber p q r s)) :
    f x ∈ strictChamber p q r s :=
  preconnected_patch_reaches_chamber p q r hr (hA.image f hf.continuousOn) hsub
    (mem_image_of_mem f hx) (image_closure_subset_closure_image hf (mem_image_of_mem f hy)) hs

/-- A normalized slot tail reaches the same strict chamber as its limiting
point, even if the limiting point is on the end of a forest band. -/
theorem normalized_tail_reaches_chamber {ι : Type*} (p q : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (f : ℝ → ℂ) (hf : Continuous f)
    (hleft : f '' Ico 0 (1 / 4) ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i))
    (hright : f '' Ioc (3 / 4) 1 ⊆ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i))
    {u : ℝ} (hu : u ∈ Icc 0 1) (hout : u ≤ 1 / 4 ∨ 3 / 4 ≤ u)
    {s : ι → Bool} (hs : f u ∈ closure (strictChamber p q r s)) :
    f 0 ∈ strictChamber p q r s ∨ f 1 ∈ strictChamber p q r s := by
  rcases hout with h | h
  · have hne : (0 : ℝ) ≠ 1 / 4 := by norm_num
    have hu' : u ∈ closure (Ico (0 : ℝ) (1 / 4)) := by
      rw [closure_Ico hne]
      exact ⟨hu.1, h⟩
    exact Or.inl (real_tail_reaches_chamber p q r hr f hf isPreconnected_Ico hleft
      ⟨le_rfl, by norm_num⟩ hu' hs)
  · have hne : (3 / 4 : ℝ) ≠ 1 := by norm_num
    have hu' : u ∈ closure (Ioc (3 / 4 : ℝ) 1) := by
      rw [closure_Ioc hne]
      exact ⟨h, hu.2⟩
    exact Or.inr (real_tail_reaches_chamber p q r hr f hf isPreconnected_Ioc hright
      ⟨by norm_num, le_rfl⟩ hu' hs)

end Bolza.CutMeshPlanarNormalTailChambers
