/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelSewing
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsModelBoundary
import all Bolza.HyperbolicPants.PlanarHalfDisk
import Bolza.ThetaFamily.DoubleAtlasClosedSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison

open Set Topology Metric
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants
open ThetaFamily.DoubleAtlasClosedSewing

/-- A cuff with its fixed label in the compact planar model. -/
def modelCuff (i : Fin 3) : Set pantsRegion :=
  {p | p.val ∈ sphere (ThetaFamily.DoublePlanarCollar.center i)
    (ThetaFamily.DoublePlanarCollar.cuffRadius i)}

variable {Z : Type} [TopologicalSpace Z]

private theorem image_cuff (left right : upper → Z) (E : Z ≃ₜ pantsRegion)
    (hleft : ∀ p, E (left p) = upperIn p) (hright : ∀ p, E (right p) = lowerIn p)
    (i : Fin 3) :
    E '' (left '' (upperIn ⁻¹' modelCuff i) ∪ right '' (lowerIn ⁻¹' modelCuff i)) =
      modelCuff i := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [hleft]; exact hq
    · rw [hright]; exact hq
  · intro hp
    have hcover : p ∈ range upperIn ∪ range lowerIn := by rw [upper_lower_cover]; exact mem_univ _
    rcases hcover with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨left q, Or.inl ⟨q, hp, rfl⟩, hleft q⟩
    · exact ⟨right q, Or.inr ⟨q, hp, rfl⟩, hright q⟩

/-- Normalized charts for two banks with exactly the three marked axis
seams identify the compact sewing and transport each cuff trace. -/
theorem exists_planar_comparison (left right : upper → Z)
    (h₁ : IsClosedEmbedding left) (h₂ : IsClosedEmbedding right)
    (hcover : range left ∪ range right = univ)
    (hcross : ∀ p q, left p = right q ↔ p = q ∧ p.val.2 = 0) :
    ∃ E : Z ≃ₜ pantsRegion,
      (∀ p, E (left p) = upperIn p) ∧ (∀ q, E (right q) = lowerIn q) ∧
      ∀ i, E '' (left '' (upperIn ⁻¹' modelCuff i) ∪ right '' (lowerIn ⁻¹' modelCuff i)) =
        modelCuff i := by
  letI upperCompact : CompactSpace upper :=
    isCompact_iff_compactSpace.mp HyperbolicPants.PlanarHalfDisk.upper_compact
  obtain ⟨E, hl, hr⟩ := closed_pair_homeomorph h₁ h₂
    (upperIn_continuous.isClosedEmbedding upperIn_injective)
    (lowerIn_continuous.isClosedEmbedding lowerIn_injective) hcover upper_lower_cover
    (fun p q => (hcross p q).trans (upper_eq_lower_iff p q).symm)
  exact ⟨E, hl, hr, image_cuff left right E hl hr⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison
