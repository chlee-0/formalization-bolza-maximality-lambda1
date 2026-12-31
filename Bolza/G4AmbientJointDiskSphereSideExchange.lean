/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientG4CutObstruction
import Mathlib.Tactic.Choose

noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskSphereSideExchange

open Set Topology PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.BersDraft.Incidence (Mixed)
open PaperSkeleton.BersDraft.Hyperelliptic
open PaperSkeleton.BersDraft.HyperellipticQuotientBasic
open PaperSkeleton.BersDraft.HyperellipticQuotientG4CutObstruction
  (not_mixed_of_fixed_of_invariant_sides)

private theorem side_cases {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
    (h : Hyperelliptic X)
    (hi : ∀ i, h.ι '' range (P.curves i).path = range (P.curves i).path) (b : Bool) :
    ∃ c : Bool, h.ι '' P.side b ⊆ P.side c := by
  have hcont : Continuous (fun w : X.val.carrier => h.ι w) :=
    @Isometry.continuous _ _ (intrinsicPseudoMetric X.val) (intrinsicPseudoMetric X.val)
      _ h.ι_isometry
  have hm : h.ι '' P.side b ⊆ P.side false ∪ P.side true := by
    rw [P.complement]
    rintro _ ⟨x, hx, rfl⟩ hz
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hz
    have hu := mem_image_of_mem h.ι hi'
    rw [hi i, h.ι_invol] at hu
    have hx' : x ∈ P.side false ∪ P.side true := by
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
    rw [P.complement] at hx'
    exact hx' (mem_iUnion.mpr ⟨i, hu⟩)
  rcases ((P.connectedSide b).isPreconnected.image _ hcont.continuousOn).subset_or_subset
      (P.openSide false) (P.openSide true) P.sides_disjoint hm with h₀ | h₁
  · exact ⟨false, h₀⟩
  · exact ⟨true, h₁⟩

/-- On an all-mixed cut, a fixed point on a cuff rules out preserving
both open pants. The orbit involution must exchange the two sides. -/
theorem swaps_theta_sides {X : GenusTwo} {l : Lengths} {P : PantsDecomposition X l}
    (A : Collars P) (h : Hyperelliptic X)
    (hi : ∀ i, h.ι '' range (P.curves i).path = range (P.curves i).path)
    (hm : Mixed A 0) (hf : (fixedPoints h ∩ range (P.curves 0).path).Nonempty) :
    ∀ b, h.ι '' P.side b = P.side (!b) := by
  choose k hk using side_cases (P := P) h hi
  have hlabels {a b : Bool} {x : X.val.carrier} (ha : x ∈ P.side a) (hb : x ∈ P.side b) : a = b := by
    cases a <;> cases b
    · rfl
    · exact (disjoint_left.mp P.sides_disjoint ha hb).elim
    · exact (disjoint_left.mp P.sides_disjoint hb ha).elim
    · rfl
  have hinv (b : Bool) : k (k b) = b := by
    obtain ⟨x, hx⟩ := (P.connectedSide b).nonempty
    have hh := hk (k b) (mem_image_of_mem h.ι (hk b (mem_image_of_mem h.ι hx)))
    rw [h.ι_invol] at hh
    exact hlabels hh hx
  have himage (b : Bool) : h.ι '' P.side b = P.side (k b) := by
    refine Subset.antisymm (hk b) fun x hx => ⟨h.ι x, ?_, h.ι_invol x⟩
    have hh := hk (k b) (mem_image_of_mem h.ι hx)
    rwa [hinv b] at hh
  have hzero : k false = true := by
    cases h₀ : k false with
    | true => rfl
    | false =>
      have h₁ : k true = true := by
        cases hk₁ : k true with
        | true => rfl
        | false =>
          have hh := hinv true
          rw [hk₁, h₀] at hh
          exact hh
      have hkeep : ∀ b, h.ι '' P.side b = P.side b := by
        intro b
        cases b
        · simpa only [h₀] using himage false
        · simpa only [h₁] using himage true
      exact (not_mixed_of_fixed_of_invariant_sides h A hkeep 0 hf hm).elim
  have hone := hinv false
  rw [hzero] at hone
  intro b
  cases b
  · simpa only [hzero, Bool.not_false] using himage false
  · simpa only [hone, Bool.not_true] using himage true

end Bolza.G4AmbientJointDiskSphereSideExchange
