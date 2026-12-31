/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandAttachment
public import Bolza.CutMeshPlanarNormalChamberFrontier
public import Bolza.CutMeshPlanarNormalSphereDisks
import all Bolza.CutMeshPlanarNormalDiskChambers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberCappedRange

open Set Metric
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalChamberFrontier
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

theorem chamber_interior_subset_unbanded (hpq : ∀ i, p i ≠ q i) (s : ι → Bool) :
    interior (closure (strictChamber p q r s)) ⊆
      ball (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i) := by
  by_cases hs : (strictChamber p q r s).Nonempty
  · rw [closure_strictChamber_eq_weak p q r s hs, interior_weakChamber p q r s hpq]
    intro z hz
    exact ⟨hz.1, (strictChamber_subset p q r s ⟨ball_subset_closedBall hz.1, hz.2⟩).2⟩
  · have he : strictChamber p q r s = ∅ := not_nonempty_iff_eq_empty.mp hs
    rw [he, closure_empty, interior_empty]
    exact empty_subset _

/-- The closed exterior and bands together with the capped chamber
ranges cover exactly the sphere minus the open cap interiors.
A filled chamber uses the empty cap. -/
theorem attachedBand_union_chambers_capped_range
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hr : ∀ i, 0 < r i) (hpq : ∀ i, p i ≠ q i)
    (K : (ι → Bool) → Set ℂ)
    (hK : ∀ s, K s ⊆ interior (closure (strictChamber p q r s))) :
    range (attachedBandMap F hR) ∪
      (⋃ s, includeComplex '' (closure (strictChamber p q r s) \ interior (K s))) =
      (⋃ s, includeComplex '' interior (K s))ᶜ := by
  classical
  rw [attachedBand_range, roundSphereBack_range]
  ext z
  constructor
  · intro hz hcap
    obtain ⟨s, x, hx, rfl⟩ := mem_iUnion.mp hcap
    have hxs := hK s (interior_subset hx)
    have hout := chamber_interior_subset_unbanded hpq s hxs
    rcases hz with (hback | ⟨y, hy, he⟩) | hpatch
    · exact hback ⟨x, hout.1, rfl⟩
    · exact hout.2 (OnePoint.coe_eq_coe.mp he ▸ hy)
    · obtain ⟨t, y, hy, he⟩ := mem_iUnion.mp hpatch
      have hyx : y = x := OnePoint.coe_eq_coe.mp he
      subst y
      by_cases h : s = t
      · subst t
        exact hy.2 hx
      · exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr h)
          (interior_subset hxs) hy.1
  · intro hz
    by_cases hback : z ∈ (includeComplex '' ball (0 : ℂ) 1)ᶜ
    · exact Or.inl (Or.inl hback)
    · obtain ⟨x, hx, rfl⟩ := (not_not.mp hback : z ∈ includeComplex '' ball (0 : ℂ) 1)
      by_cases hb : x ∈ ⋃ i, closedBand (p i) (q i) (r i)
      · exact Or.inl (Or.inr ⟨x, hb, rfl⟩)
      · have hfree : x ∈ closedBall (0 : ℂ) 1 \ ⋃ i, closedBand (p i) (q i) (r i) :=
          ⟨ball_subset_closedBall hx, hb⟩
        obtain ⟨s, hs⟩ := connectedComponentIn_eq_strictChamber p q r hr hfree
        have hxs : x ∈ strictChamber p q r s := hs ▸ mem_connectedComponentIn hfree
        have hnc : x ∉ interior (K s) := fun h => hz (mem_iUnion.mpr ⟨s, x, h, rfl⟩)
        exact Or.inr (mem_iUnion.mpr ⟨s, x, ⟨subset_closure hxs, hnc⟩, rfl⟩)

end Bolza.CutMeshPlanarNormalChamberCappedRange
