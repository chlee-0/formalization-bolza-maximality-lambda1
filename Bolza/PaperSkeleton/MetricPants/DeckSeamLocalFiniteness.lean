/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartNativeMinimum
public import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.DeckSeamLocalFiniteness

open Set Topology Metric Model
open ThinPartNativeMinimum
open scoped UpperHalfPlane

variable {ι : Type*} [Finite ι]

def translateFamily (X : Surface) (K : Subgroup X.group) (S : ι → Set ℍ)
    (j : ι × K) : Set ℍ :=
  (j.2.val : ℍ ≃ᵢ ℍ) '' S j.1

private theorem ambient_family_locallyFinite (X : Surface) (S : ι → Set ℍ)
    (hS : ∀ i, IsCompact (S i)) :
    LocallyFinite (fun j : ι × X.group => (j.2 : ℍ ≃ᵢ ℍ) '' S j.1) := by
  intro z
  let U := ⋃ i, S i
  have hU : IsCompact U := isCompact_iUnion hS
  obtain ⟨r, _, hball⟩ := hU.isBounded.subset_closedBall_lt 0 z
  let M : Set X.group := {g | ∃ p ∈ U, dist p ((g : ℍ ≃ᵢ ℍ) p) ≤ r + 1}
  have hM : M.Finite := finite_motions X.group X.disjoint U hU (r + 1)
  refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ((toFinite (univ : Set ι)).prod hM).subset ?_⟩
  rintro ⟨i, k⟩ ⟨w, ⟨u, hu, huw⟩, hw⟩
  have huU : u ∈ U := mem_iUnion.mpr ⟨i, hu⟩
  have hu' : dist u z ≤ r := hball huU
  have hw' : dist w z < 1 := hw
  refine ⟨mem_univ i, ⟨u, huU, ?_⟩⟩
  rw [huw]
  have hd := dist_triangle u z w
  rw [dist_comm z w] at hd
  linarith only [hd, hu', hw']

/-- The translates of finitely many compact seam segments form a locally
finite family in the actual hyperbolic cover. -/
theorem deck_seams_locallyFinite (X : Surface) (K : Subgroup X.group) (S : ι → Set ℍ)
    (hS : ∀ i, IsCompact (S i)) : LocallyFinite (translateFamily X K S) := by
  let e : ι × K → ι × X.group := fun j => (j.1, j.2.val)
  have he : Function.Injective e := by
    intro j k h
    have h₁ : j.1 = k.1 := congrArg (fun a : ι × X.group => a.1) h
    have h₂ : j.2.val = k.2.val := congrArg (fun a : ι × X.group => a.2) h
    exact Prod.ext h₁ (Subtype.ext h₂)
  exact (ambient_family_locallyFinite X S hS).comp_injective he

theorem deck_seam_complement_open (X : Surface) (K : Subgroup X.group) (S : ι → Set ℍ)
    (hS : ∀ i, IsCompact (S i)) {C : Set ℍ} (hC : IsOpen C) :
    IsOpen (C \ ⋃ j, translateFamily X K S j) := by
  exact hC.sdiff ((deck_seams_locallyFinite X K S hS).isClosed_iUnion fun j =>
    ((hS j.1).image (j.2.val : ℍ ≃ᵢ ℍ).continuous).isClosed)

end Bolza.PaperSkeleton.MetricPants.DeckSeamLocalFiniteness
