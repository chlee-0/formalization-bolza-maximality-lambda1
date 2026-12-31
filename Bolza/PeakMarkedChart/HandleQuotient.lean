/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakMarkedChart.OverlapHandles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakMarkedChart.HandleQuotient

open Set Topology Function PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorCrossingPair HyperellipticQuotientG9SeparatorCollarBands
open HyperellipticQuotientG9SeparatorMarkedOverlap
open PeakMarkedChart.OverlapBands PeakMarkedChart.OverlapHandles
open scoped unitInterval

variable {X : GenusTwo} {P : CrossingPair X} {U : Set X.val.carrier}

abbrev Pieces := (unitInterval × unitInterval) ⊕
  ((unitInterval × unitInterval) ⊕ (unitInterval × unitInterval))

def region (O : MarkedOverlap P U) : Set X.val.carrier := band O.first O.r ∪ band O.second O.s

def assembled (O : MarkedOverlap P U) (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O)) : C(Pieces, X.val.carrier) :=
  ⟨Sum.elim (patch O) (Sum.elim H.map K.map),
    (patch O).continuous.sumElim (H.map.continuous.sumElim K.map.continuous)⟩

theorem assembled_mem (O : MarkedOverlap P U) (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O)) (p : Pieces) :
    assembled O H K p ∈ region O := by
  rcases p with w | (w | w)
  · exact Or.inl ((patch_range O).subset (mem_range_self w)).1
  · exact Or.inl (H.cover.subset (Or.inr (mem_range_self w)))
  · exact Or.inr (K.cover.subset (Or.inr (mem_range_self w)))

/-- Rejoin the actual overlap disk and its two handles in the surface. -/
def rejoin (O : MarkedOverlap P U) (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O)) : C(Pieces, region O) :=
  ⟨fun p => ⟨assembled O H K p, assembled_mem O H K p⟩,
    (assembled O H K).continuous.subtype_mk (assembled_mem O H K)⟩

theorem rejoin_surjective (O : MarkedOverlap P U) (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O)) : Surjective (rejoin O H K) := by
  intro z
  have hz : z.val ∈ band O.first O.r ∪ band O.second O.s := z.property
  rcases hz with hz | hz
  · rcases H.cover.symm.subset hz with ⟨w, he⟩ | ⟨w, he⟩
    · exact ⟨Sum.inl w, Subtype.ext he⟩
    · exact ⟨Sum.inr (Sum.inl w), Subtype.ext he⟩
  · rcases K.cover.symm.subset hz with ⟨w, he⟩ | ⟨w, he⟩
    · exact ⟨Sum.inl (w.2, w.1), Subtype.ext he⟩
    · exact ⟨Sum.inr (Sum.inr w), Subtype.ext he⟩

/-- With the seam equations from `HandleSeams`, this is the geometric
quotient of the disk and the two rectangles along their marked ends. -/
def rejoinedHomeomorph (O : MarkedOverlap P U) (H : Handle (band O.first O.r) (patch O))
    (K : Handle (band O.second O.s) (swappedPatch O)) :
    Quotient (Setoid.ker (rejoin O H K)) ≃ₜ region O :=
  IsQuotientMap.homeomorph (f := rejoin O H K)
    ((rejoin O H K).continuous.isClosedMap.isQuotientMap (rejoin O H K).continuous
      (rejoin_surjective O H K))

end Bolza.PeakMarkedChart.HandleQuotient
