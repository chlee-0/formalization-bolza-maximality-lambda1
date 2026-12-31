/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.MatchingCuffs
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitComplement
import Bolza.PaperSkeleton.BolzaFN.C7Theta.ReferenceGenus
import Bolza.PaperSkeleton.BolzaFN.Point

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.FixedCuffFamily

open Set
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open ReferenceGenus (fixedGenusTwo)
open BranchMarks (quotientMap)

private theorem footprints {M : Type} (Q : M → SphereMarking.Sphere) (traces : Fin 3 → Set M)
    (htrace : ∀ i, traces i = Q ⁻¹' Matching.edge i) :
    Pairwise (fun i j => Disjoint (traces i) (traces j)) ∧
      (⋃ i, traces i)ᶜ = Q ⁻¹' SlitComplement.uncut := by
  constructor
  · intro i j hij
    exact (congrArg₂ Disjoint (htrace i) (htrace j)).mpr
      ((Matching.edge_disjoint hij).preimage Q)
  · calc
      (⋃ i, traces i)ᶜ = (⋃ i, Q ⁻¹' Matching.edge i)ᶜ :=
        congrArg (fun s : Set M => sᶜ) (iUnion_congr htrace)
      _ = Q ⁻¹' SlitComplement.uncut := by
        rw [SlitComplement.uncut, preimage_compl, preimage_iUnion]

theorem exists_reference_cuffs :
    ∃ c : Fin 3 → Geodesics.SimpleGeodesic (surface bolzaWitness),
      (∀ i, (c i).length = BolzaFN.lengths.val i) ∧
      Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) ∧
      (⋃ i, range (c i).path)ᶜ = quotientMap ⁻¹' SlitComplement.uncut := by
  obtain ⟨c, hl, hc⟩ := MatchingCuffs.exists_matching_cuffs
  exact ⟨c, hl, footprints quotientMap (fun i => range (c i).path) hc⟩

theorem exists_fixed_cuffs :
    ∃ c : Fin 3 → Geodesics.SimpleGeodesic fixedGenusTwo.val,
      (∀ i, (c i).length = BolzaFN.lengths.val i) ∧
      Pairwise (fun i j => Disjoint (range (c i).path) (range (c j).path)) ∧
      (⋃ i, range (c i).path)ᶜ = quotientMap ⁻¹' SlitComplement.uncut :=
  exists_reference_cuffs

end Bolza.PaperSkeleton.BolzaFN.C7Theta.FixedCuffFamily
