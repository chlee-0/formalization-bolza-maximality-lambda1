/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.Relative

open CategoryTheory CategoryTheory.Limits Set TauCeti

abbrev Disk := TopCat.disk.{0} 6
abbrev DiskBoundary := TopCat.diskBoundary.{0} 6
abbrev center : Disk := diskCenter 6
abbrev boundaryInclusion : DiskBoundary ⟶ Disk := TopCat.diskBoundaryInclusion 6
abbrev coeff := ModuleCat.of (ZMod 2) (ZMod 2)

variable {M : Type} [TopologicalSpace M]

/-- The relative fundamental class of the real six-disk with mod two coefficients. -/
def fundamental : ((diskBoundaryPair.{0} 6).singularHomology coeff 6 :
    ModuleCat (ZMod 2)) :=
  ConcreteCategory.hom (singularHomologyDiskBoundaryPairIso coeff 6).inv 1

theorem fundamental_ne_zero : fundamental ≠ 0 := by
  let e := singularHomologyDiskBoundaryPairIso coeff 6
  intro h
  have h0 : ConcreteCategory.hom e.inv 0 = 0 := map_zero (ConcreteCategory.hom e.inv)
  apply one_ne_zero (α := ZMod 2)
  apply (ConcreteCategory.bijective_of_isIso e.inv).1
  exact h.trans h0.symm

/-- A continuous disk map defines a map of pairs when its boundary misses the support. -/
def pairMap (f : C(Disk, M)) {K : Set M} (hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K) :
    diskBoundaryPair.{0} 6 ⟶ TopPair.ofSubset (Kᶜ : Set (TopCat.of M)) :=
  TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun b => ⟨f (boundaryInclusion b), hK b⟩,
      (f.continuous.comp boundaryInclusion.hom.continuous).subtype_mk _⟩) rfl

@[simp]
theorem pairMap_fst (f : C(Disk, M)) {K : Set M}
    (hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K) :
    TopPair.Hom.fst (pairMap f hK) = TopCat.ofHom f := rfl

def relativeImage (f : C(Disk, M)) {K : Set M}
    (hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K) :
    (localHomology coeff K 6 : ModuleCat (ZMod 2)) :=
  TopPair.singularHomologyMap (pairMap f hK) coeff 6 fundamental

/-- Restriction in the target commutes with the relative pushforward of the disk class. -/
theorem relativeImage_restrict (f : C(Disk, M)) {K S : Set M} (hSK : S ⊆ K)
    (hK : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ K) :
    localHomologyRestriction coeff hSK 6 (relativeImage f hK) =
      relativeImage f (fun b hb => hK b (hSK hb)) := by
  have hpair : pairMap f hK ≫ TopPair.ofSubsetMap (𝟙 (TopCat.of M))
      (compl_subset_compl.2 hSK) = pairMap f (fun b hb => hK b (hSK hb)) := by
    apply TopPair.hom_ext_of_fst
    simp only [TopPair.Hom.fst_comp, pairMap_fst]
    have hfst : TopPair.Hom.fst (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of M)
        (B := Kᶜ) (B' := Sᶜ) (𝟙 (TopCat.of M)) (compl_subset_compl.2 hSK)) =
        𝟙 (TopCat.of M) :=
      TopPair.ofSubsetMap_fst (X := TopCat.of M) (Y := TopCat.of M)
        (B := Kᶜ) (B' := Sᶜ) (𝟙 (TopCat.of M)) (compl_subset_compl.2 hSK)
    rw [hfst]
    change (TopCat.ofHom f : TopCat.of Disk ⟶ TopCat.of M) ≫ 𝟙 (TopCat.of M) = TopCat.ofHom f
    exact Category.comp_id (TopCat.ofHom f : TopCat.of Disk ⟶ TopCat.of M)
  unfold relativeImage
  rw [← ModuleCat.comp_apply, localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp,
    hpair]

/-- At an omitted point the map factors through the zero group H₆(D,D). -/
theorem relativeImage_eq_zero_of_notMem_range (f : C(Disk, M)) {y : M}
    (hy : y ∉ range f) (h : ∀ b : DiskBoundary, f (boundaryInclusion b) ∉ ({y} : Set M)) :
    relativeImage f h = 0 := by
  let hpre : f ⁻¹' ({y} : Set M) ⊆ (∅ : Set Disk) := fun x hx => (hy ⟨x, hx⟩).elim
  let hEmpty : ∀ b : DiskBoundary, (ContinuousMap.id Disk) (boundaryInclusion b) ∉
      (∅ : Set Disk) := fun _ => notMem_empty _
  have hpair : pairMap (ContinuousMap.id Disk) hEmpty ≫
      TopPair.ofSubsetMap (TopCat.ofHom f) ((mapsTo_preimage f ({y} : Set M)ᶜ).mono_left
        (compl_subset_compl.2 hpre)) = pairMap f h := by
    apply TopPair.hom_ext_of_fst
    simp only [TopPair.Hom.fst_comp, pairMap_fst, TopPair.ofSubsetMap_fst]
    exact Category.id_comp _
  unfold relativeImage
  rw [← hpair, TopPair.singularHomologyMap_comp]
  have hz := (isZero_localHomology_empty (M := Disk) coeff 6).eq_zero_of_src
    (localHomologyMap coeff f hpre 6)
  rw [localHomologyMap_def] at hz
  rw [hz, comp_zero]; rfl

end Bolza.PaperSkeleton.IntegratedChart.Relative
