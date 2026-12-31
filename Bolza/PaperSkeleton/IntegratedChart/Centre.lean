/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.IntegratedChart.Relative
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.Centre

open CategoryTheory Topology Set TauCeti Relative

variable {M : Type} [TopologicalSpace M] [T1Space M]

/-- Excision across the single preimage, using the open local homeomorphism near zero. -/
theorem isIso_at_centre (f : C(Disk, M))
    (hUnique : f ⁻¹' ({f Relative.center} : Set M) ⊆ ({Relative.center} : Set Disk))
    (hLocal : IsLocalHomeomorphOn f ({Relative.center} : Set Disk)) :
    IsIso (localHomologyMap coeff f hUnique 6) := by
  obtain ⟨e, hx, he⟩ := hLocal Relative.center (mem_singleton Relative.center)
  let j : C(e.source, Disk) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : IsOpenEmbedding j := e.open_source.isOpenEmbedding_subtypeVal
  have hfj : IsOpenEmbedding (f ∘ j) := by
    change IsOpenEmbedding (e.source.domRestrict f)
    rw [he]
    exact e.isOpenEmbedding_restrict
  exact isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp coeff j hj f hfj
    ⟨Relative.center, hx⟩ hUnique 6

/-- The disk class gives nonzero mod two degree at the centre value. -/
theorem relativeImage_ne_zero_at_centre (f : C(Disk, M))
    (hUnique : f ⁻¹' ({f Relative.center} : Set M) ⊆ ({Relative.center} : Set Disk))
    (hLocal : IsLocalHomeomorphOn f ({Relative.center} : Set Disk))
    (h : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ ({f Relative.center} : Set M)) :
    relativeImage f h ≠ 0 := by
  letI seedIso := isIso_singularHomologyMap_diskBoundaryPairToComplDiskCenter coeff 6 6
  letI centreIso := isIso_at_centre f hUnique hLocal
  have hpair : diskBoundaryPairToComplDiskCenter.{0} 6 ≫
      TopPair.ofSubsetMap (TopCat.ofHom f)
        ((mapsTo_preimage f ({f Relative.center} : Set M)ᶜ).mono_left (compl_subset_compl.2 hUnique)) =
        pairMap f h := by
    apply TopPair.hom_ext_of_fst
    simp only [TopPair.Hom.fst_comp, diskBoundaryPairToComplDiskCenter_fst,
      TopPair.ofSubsetMap_fst, pairMap_fst]
    change 𝟙 (TopCat.of Disk) ≫ (TopCat.ofHom f : TopCat.of Disk ⟶ TopCat.of M) = TopCat.ofHom f
    exact Category.id_comp (TopCat.ofHom f : TopCat.of Disk ⟶ TopCat.of M)
  have hmap : TopPair.singularHomologyMap (pairMap f h) coeff 6 =
      TopPair.singularHomologyMap (diskBoundaryPairToComplDiskCenter.{0} 6) coeff 6 ≫
        localHomologyMap coeff f hUnique 6 := by
    rw [← hpair, TopPair.singularHomologyMap_comp, localHomologyMap_def]
  letI imageIso : IsIso (TopPair.singularHomologyMap (pairMap f h) coeff 6) := by
    rw [hmap]
    infer_instance
  intro hz
  have h0 : ConcreteCategory.hom (TopPair.singularHomologyMap (pairMap f h) coeff 6) 0 = 0 :=
    map_zero (ConcreteCategory.hom (TopPair.singularHomologyMap (pairMap f h) coeff 6))
  apply fundamental_ne_zero
  apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap (pairMap f h) coeff 6)).1
  exact hz.trans h0.symm

end Bolza.PaperSkeleton.IntegratedChart.Centre
