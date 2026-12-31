/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalReferenceCaps
import all Bolza.HyperbolicPants.PlanarHalfDisk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalReferenceBanks

open Set Topology
open ThinPartFermi (Plane)
open PaperSkeleton.Theta (pantsRegion)
open HyperbolicPants.PlanarPants
open PaperSkeleton.BersDraft.CutMeshEqualityPantsPlanarComparison (modelCuff)
open CutMeshPlanarNormalPlaneInSphere CutMeshPlanarNormalReferenceCaps

variable {Z : Type*} [TopologicalSpace Z]

private theorem exists_reference_chart (f : Z → OnePoint Plane) (hf : IsEmbedding f)
    (hr : range f = (⋃ i, interior (refCap i))ᶜ) :
    ∃ E : Z ≃ₜ pantsRegion, ∀ z, includePlane (E z).val = f z := by
  let P : pantsRegion → OnePoint Plane := fun p => includePlane p.val
  have hp : IsEmbedding P := includePlane_embedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hpR : range P = includePlane '' pantsRegion := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  have heq : range f = range P := hr.trans (refCap_complement_interiors.trans hpR.symm)
  let I := Homeomorph.setCongr heq
  let E := hf.toHomeomorph.trans (I.trans hp.toHomeomorph.symm)
  refine ⟨E, fun z => ?_⟩
  change P (hp.toHomeomorph.symm (I (hf.toHomeomorph z))) = f z
  exact congrArg Subtype.val (hp.toHomeomorph.apply_symm_apply (I (hf.toHomeomorph z)))

private theorem reference_chart_mem_cuff {ι : Type*} (f : Z → OnePoint Plane) (hf : IsEmbedding f)
    (E : Z ≃ₜ pantsRegion) (hE : ∀ z, includePlane (E z).val = f z)
    (label : ι → Fin 3) (cuff : ι → Set Z) (hc : ∀ i, f '' cuff i = frontier (refCap (label i)))
    (i : ι) (z : Z) : E z ∈ modelCuff (label i) ↔ z ∈ cuff i := by
  rw [← refCap_frontier_on_pants]
  change includePlane (E z).val ∈ frontier (refCap (label i)) ↔ z ∈ cuff i
  rw [hE z, ← hc i]
  constructor
  · rintro ⟨w, hw, he⟩
    exact hf.injective he ▸ hw
  · exact mem_image_of_mem f

/-- Extract both banks from the geometric embedding with its exact
reference-cap complement and labelled boundary. -/
theorem exists_banks_from_reference_embedding {ι : Type*} (f : Z → OnePoint Plane) (hf : IsEmbedding f)
    (hr : range f = (⋃ i, interior (refCap i))ᶜ)
    (label : ι → Fin 3) (cuff : ι → Set Z)
    (hc : ∀ i, f '' cuff i = frontier (refCap (label i))) :
    ∃ left right : upper → Z,
      IsClosedEmbedding left ∧ IsClosedEmbedding right ∧
      range left ∪ range right = univ ∧
      (∀ p q, left p = right q ↔ p = q ∧ p.val.2 = 0) ∧
      ∀ i, cuff i =
        left '' (upperIn ⁻¹' modelCuff (label i)) ∪ right '' (lowerIn ⁻¹' modelCuff (label i)) := by
  obtain ⟨E, hE⟩ := exists_reference_chart f hf hr
  letI upperCompact : CompactSpace upper :=
    isCompact_iff_compactSpace.mp HyperbolicPants.PlanarHalfDisk.upper_compact
  let left := E.symm ∘ upperIn
  let right := E.symm ∘ lowerIn
  have hleft : IsClosedEmbedding left :=
    E.symm.isClosedEmbedding.comp (upperIn_continuous.isClosedEmbedding upperIn_injective)
  have hright : IsClosedEmbedding right :=
    E.symm.isClosedEmbedding.comp (lowerIn_continuous.isClosedEmbedding lowerIn_injective)
  refine ⟨left, right, hleft, hright, ?_, ?_, ?_⟩
  · change range (E.symm ∘ upperIn) ∪ range (E.symm ∘ lowerIn) = univ
    rw [range_comp, range_comp, ← image_union, upper_lower_cover, image_univ, E.symm.surjective.range_eq]
  · intro p q
    change E.symm (upperIn p) = E.symm (lowerIn q) ↔ _
    rw [E.symm.injective.eq_iff, upper_eq_lower_iff]
  · intro i
    ext z
    have hm := reference_chart_mem_cuff f hf E hE label cuff hc i z
    constructor
    · intro hz
      have he : E z ∈ range upperIn ∪ range lowerIn := by rw [upper_lower_cover]; exact mem_univ _
      rcases he with ⟨p, hp⟩ | ⟨p, hp⟩
      · refine Or.inl ⟨p, ?_, ?_⟩
        · change upperIn p ∈ modelCuff (label i)
          exact hp.symm ▸ hm.mpr hz
        · change E.symm (upperIn p) = z
          rw [hp, E.symm_apply_apply]
      · refine Or.inr ⟨p, ?_, ?_⟩
        · change lowerIn p ∈ modelCuff (label i)
          exact hp.symm ▸ hm.mpr hz
        · change E.symm (lowerIn p) = z
          rw [hp, E.symm_apply_apply]
    · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
      · apply hm.mp
        rw [← he]
        change E (E.symm (upperIn p)) ∈ modelCuff (label i)
        rwa [E.apply_symm_apply]
      · apply hm.mp
        rw [← he]
        change E (E.symm (lowerIn p)) ∈ modelCuff (label i)
        rwa [E.apply_symm_apply]

end Bolza.CutMeshPlanarNormalReferenceBanks
