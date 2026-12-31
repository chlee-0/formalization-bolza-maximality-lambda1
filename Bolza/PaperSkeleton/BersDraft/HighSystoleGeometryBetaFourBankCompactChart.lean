/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTransport
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankModel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCompactChart

open Set Topology
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open HighSystoleGeometryBetaFourBankModel
open HighSystoleGeometryBetaFourBankCapTransport
open CutMeshPlanarNormalSphereCapInversion

private theorem interior_includeComplex_image (A : Set ℂ) :
    interior (includeComplex '' A) = includeComplex '' interior A := by
  have he : IsOpenEmbedding includeComplex := OnePoint.isOpenEmbedding_coe
  have hsub : interior (includeComplex '' A) ⊆ range includeComplex :=
    interior_subset.trans (image_subset_range _ _)
  rw [← image_preimage_eq_of_subset hsub,
    he.isOpenMap.preimage_interior_eq_interior_preimage he.continuous,
    preimage_image_eq _ he.injective]

/-- The compact carrier left by four disjoint convex caps has the
four-holed model as its chart. The marking is read from the boundary
of the realized piece after using this chart. -/
theorem exists_compact_chart_of_cap_embedding {Z : Type} [TopologicalSpace Z]
    (f : Z → OnePoint ℂ) (hf : IsEmbedding f) (A : Fin 4 → Set ℂ)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hi : ∀ i, (interior (A i)).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hr : range f = (⋃ i, includeComplex '' interior (A i))ᶜ) :
    Nonempty (Z ≃ₜ fourHoledRegion) := by
  obtain ⟨H, hH⟩ := exists_four_model_cap_transport A hc hv hi hd
  have hInt (i : Fin 4) : H '' (includeComplex '' interior (A i)) = interior (modelCap i) := by
    rw [← interior_includeComplex_image, H.image_interior, hH]
  have hRange : range (H ∘ f) = (⋃ i, interior (modelCap i))ᶜ := by
    rw [range_comp, hr, image_compl_eq H.bijective, image_iUnion]
    simp only [hInt]
  obtain ⟨E, _⟩ := exists_model_chart (H ∘ f) (H.isEmbedding.comp hf) hRange
  exact ⟨E⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCompactChart
