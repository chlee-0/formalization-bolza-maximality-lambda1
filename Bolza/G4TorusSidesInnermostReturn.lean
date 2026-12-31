/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSmallerReturn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesInnermostReturn

open Set Topology TauCeti
open G4TorusSidesReturnRegion G4TorusSidesSmallerReturn

variable {ι κ : Type*} {L : ι → C(ℝ, ℂ)} {M : κ → C(ℝ, ℂ)}

/-- From a starting return, minimize the finite number of contacts
in its closed subregions. A visit by either family to the interior
would give a strictly smaller contact set. -/
theorem exists_innermost_return (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    (hpL : ∀ i k, range (L i) = range (L k) ∨ Disjoint (range (L i)) (range (L k)))
    (hpM : ∀ j k, range (M j) = range (M k) ∨ Disjoint (range (M j)) (range (M k)))
    (hcL : ∀ i (A : Set ℂ), IsCompact A → IsCompact (L i ⁻¹' A))
    (hcM : ∀ j (A : Set ℂ), IsCompact A → IsCompact (M j ⁻¹' A))
    (hfinite : (D.region ∩ (trace L ∩ trace M)).Finite) :
    ∃ E : ReturnRegion L M, E.region ⊆ D.region ∧
      Disjoint (interior E.region) (trace L ∪ trace M) := by
  classical
  let C := trace L ∩ trace M
  let R (n : ℕ) : Prop := ∃ E : ReturnRegion L M,
    E.region ⊆ D.region ∧ (E.region ∩ C).ncard = n
  have hex : ∃ n, R n := ⟨(D.region ∩ C).ncard, D, subset_rfl, rfl⟩
  obtain ⟨E, hED, hE⟩ := Nat.find_spec hex
  have hmin (F : ReturnRegion L M) (hF : F.region ⊆ E.region) :
      ¬ (F.region ∩ C) ⊂ (E.region ∩ C) := by
    intro hlt
    have hf : (E.region ∩ C).Finite :=
      hfinite.subset (inter_subset_inter hED subset_rfl)
    have hc := ncard_lt_ncard hlt hf
    have hR : R (F.region ∩ C).ncard := ⟨F, hF.trans hED, rfl⟩
    exact (not_lt_of_ge (hE.trans_le (Nat.find_min' hex hR))) hc
  refine ⟨E, hED, disjoint_left.mpr ?_⟩
  intro z hz htrace
  rcases htrace with hL | hM
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hL
    obtain ⟨r, hr⟩ := hi
    have hz' : L i r ∈ interior E.region := hr.symm ▸ hz
    obtain ⟨F, hF, hlt⟩ := exists_smaller_return E hiL hiM hpL hcL hz'
    exact hmin F hF hlt
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hM
    obtain ⟨r, hr⟩ := hi
    have hz' : M i r ∈ interior (E.swap hiL).region := by
      rw [ReturnRegion.region_swap]
      exact hr.symm ▸ hz
    obtain ⟨F, hF, hlt⟩ := exists_smaller_return (E.swap hiL) hiM hiL hpM hcM hz'
    have hF' : (F.swap hiM).region ⊆ E.region := by
      rw [ReturnRegion.region_swap]
      rwa [ReturnRegion.region_swap] at hF
    have hlt' : ((F.swap hiM).region ∩ C) ⊂ (E.region ∩ C) := by
      rw [ReturnRegion.region_swap]
      rwa [ReturnRegion.region_swap, inter_comm (trace M) (trace L)] at hlt
    exact hmin (F.swap hiM) hF' hlt'

/-- An interior-free return has the full union of the two traces
exactly on its rim. -/
theorem traces_on_innermost_rim (D : ReturnRegion L M)
    (hiL : ∀ i, Function.Injective (L i)) (hiM : ∀ j, Function.Injective (M j))
    (hd : Disjoint (interior D.region) (trace L ∪ trace M)) :
    (trace L ∪ trace M) ∩ D.region = D.rim := by
  obtain ⟨hA, hfront, _⟩ := D.region_properties hiL hiM
  ext x
  constructor
  · rintro ⟨hx, hxA⟩
    exact hfront.subset ⟨subset_closure hxA, fun h => disjoint_left.mp hd h hx⟩
  · intro hx
    refine ⟨?_, subset_filledHull hx⟩
    rcases hx with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · exact Or.inl (mem_iUnion.mpr ⟨D.i, mem_range_self t⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨D.j, mem_range_self t⟩)

end Bolza.G4TorusSidesInnermostReturn
