/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimInterfaces

open Set TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside inside_open)

/-- Read the common interface from compatible old boundary traces.
The old inner region and the lower pieces form one side. The upper
pieces form the other side. Old sector interfaces contribute only
their collar marks. -/
theorem band_interfaces {ι : Type*} {I T : Set ℂ}
    (K L H A R : ι → Set ℂ)
    (hHK : ∀ i, H i ⊆ K i)
    (hmeet : ∀ i, L i ∩ H i = R i)
    (hinner : ∀ i, I ∩ K i ⊆ T)
    (hLtrace : ∀ i j, i ≠ j → L i ∩ K j ⊆ T)
    (hTrace : ∀ i, T ∩ K i ⊆ A i)
    (hHtrace : ∀ i, H i ∩ A i ⊆ R i)
    (hIR : Disjoint I (⋃ i, R i)) :
    let B := I ∪ ⋃ i, L i
    let C := ⋃ i, H i
    I ⊆ B \ C ∧ B ∩ C = ⋃ i, R i := by
  let B := I ∪ ⋃ i, L i
  let C := ⋃ i, H i
  have hIH : Disjoint I C := by
    apply disjoint_left.mpr
    intro z hz hzC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
    have hA := hTrace i ⟨hinner i ⟨hz, hHK i hi⟩, hHK i hi⟩
    exact disjoint_left.mp hIR hz (mem_iUnion.mpr ⟨i, hHtrace i ⟨hi, hA⟩⟩)
  refine ⟨fun z hz => ⟨Or.inl hz, fun h => disjoint_left.mp hIH hz h⟩, ?_⟩
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz.2
    rcases hz.1 with hI | hL
    · exact (disjoint_left.mp hIH hI hz.2).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hL
      by_cases h : i = j
      · subst j
        exact mem_iUnion.mpr ⟨i, (hmeet i).subset ⟨hi, hj⟩⟩
      · have hT := hLtrace i j h ⟨hi, hHK j hj⟩
        exact mem_iUnion.mpr ⟨j, hHtrace j ⟨hj, hTrace j ⟨hT, hHK j hj⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hz' := (hmeet i).symm.subset hi
    exact ⟨Or.inr (mem_iUnion.mpr ⟨i, hz'.1⟩), mem_iUnion.mpr ⟨i, hz'.2⟩⟩

/-- The interior of each outer piece approaches the whole new arc.
The old region and the other sectors miss that interior, so it
supplies exterior points arbitrarily close to the sewn rim. -/
theorem rim_in_closure_of_outer_side {ι : Type*} {I : Set ℂ}
    (K L P R : ι → Set ℂ)
    (hP : ∀ i, IsJordanCurve (P i))
    (hK : ∀ i, filledHull (P i) ⊆ K i) (hL : ∀ i, L i ⊆ K i)
    (hI : ∀ i, Disjoint I (interior (K i)))
    (hother : ∀ i j, i ≠ j → Disjoint (K i) (interior (K j)))
    (hmeet : ∀ i, L i ∩ filledHull (P i) = R i) (hR : ∀ i, R i ⊆ P i) :
    (⋃ i, R i) ⊆ closure ((⋃ i, filledHull (P i)) \ (I ∪ ⋃ i, L i)) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have hsub : inside (P i) ⊆ (⋃ i, filledHull (P i)) \ (I ∪ ⋃ i, L i) := by
    intro w hw
    have hwi : w ∈ interior (K i) :=
      interior_maximal (sdiff_subset.trans (hK i)) (inside_open (hP i)) hw
    refine ⟨mem_iUnion.mpr ⟨i, hw.1⟩, ?_⟩
    rintro (hwI | hwL)
    · exact disjoint_left.mp (hI i) hwI hwi
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hwL
      by_cases h : j = i
      · subst j
        exact hw.2 (hR i ((hmeet i).subset ⟨hj, hw.1⟩))
      · exact disjoint_left.mp (hother j i h) (hL j hj) hwi
  have hcl : closure (inside (P i)) = filledHull (P i) := (hP i).closure_filledHull_sdiff
  exact closure_mono hsub (hcl.symm.subset (subset_filledHull (hR i hi)))

end Bolza.G4AmbientJointDiskRimInterfaces
