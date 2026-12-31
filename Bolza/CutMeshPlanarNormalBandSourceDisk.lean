/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalAttachmentDiskCoordinates
public import Bolza.CutMeshPlanarNormalBandAttachmentReindex
public import Bolza.CutMeshPlanarNormalBandDepth
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandSourceDisk

open Set Metric Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open CutMeshPlanarNormalAttachmentDiskCoordinates CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentReindex CutMeshPlanarNormalBandDepth
open CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalLevelWindow

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}

def bandLevelInterior (r : ℝ) : Set (LevelInterval r) :=
  {t | t.val ≠ -r ∧ t.val ≠ r}

def outerBandPoint
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (i : ι) (b : Bool) (t : LevelInterval (r i)) : Disk :=
  halfBandDisk (F i) b (t, 0)

private theorem open_level_image {r : ℝ} (e : unitInterval ≃ₜ LevelInterval r)
    (he : (e 0).val = -r ∧ (e 1).val = r) :
    e '' openParameters = bandLevelInterior r := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun h => hu.1 (e.injective (Subtype.ext (h.trans he.1.symm))),
      fun h => hu.2 (e.injective (Subtype.ext (h.trans he.2.symm)))⟩
  · intro ht
    obtain ⟨u, rfl⟩ := e.surjective t
    exact ⟨u, ⟨fun h => ht.1 ((congrArg (fun v => (e v).val) h).trans he.1),
      fun h => ht.2 ((congrArg (fun v => (e v).val) h).trans he.2)⟩, rfl⟩

private theorem outside_arcs_disjoint
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j))) :
    Pairwise fun j k : ι × Bool =>
      Disjoint (range (outerBandPoint F j.1 j.2)) (range (outerBandPoint F k.1 k.2)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, rfl⟩ ⟨u, he⟩
  by_cases h : i = j
  · subst j
    rcases ((halfBandDisk_fibre (F i) c b (u, 0) (t, 0)).mp he).2 with ⟨hcb, _⟩ | ⟨h0, _⟩
    · exact hne (Prod.ext rfl hcb.symm)
    · exact zero_ne_one h0
  · have ht : (outerBandPoint F i b t).val ∈ closedBand (p i) (q i) (r i) := (F i _).property
    have hu : (outerBandPoint F j c u).val ∈ closedBand (p j) (q j) (r j) := (F j _).property
    exact Set.disjoint_left.mp (hd h) ht ((congrArg (fun z : Disk => z.val) he) ▸ hu)

/-- The unsewn band source is a disk. Its base portion retains the rim
outside the open windows, and each rectangle retains the middle side
and its two transverse ends. -/
theorem exists_bandSource_disk
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hr : ∀ i, 0 < r i) :
    ∃ H : BandAttachment F ≃ₜ PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk,
      (∀ x, (H (leftPoint _ _ x)).val ∈ sphere (0 : Plane) 1 ↔
        x.val ∈ sphere (0 : ℂ) 1 ∧ ∀ i b, x ∉ outerBandPoint F i b '' bandLevelInterior (r i)) ∧
      (∀ i (b : Bool) (t : LevelInterval (r i)) (u : unitInterval),
        (H (rightPoint _ _ ⟨i, b, t, u⟩)).val ∈ sphere (0 : Plane) 1 ↔
          t.val = -r i ∨ t.val = r i ∨ u = 1) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨D, hD⟩ := exists_round_attachment_disk
  choose e he using (fun i : ι => exists_band_level_chart (hr i))
  choose E hE using (fun i : ι => exists_band_rectangle_disk (hr i))
  let P : DiskAttachingFamily D (fun j : ι × Bool => E j.1) := {
    baseArc := fun j t => outerBandPoint F j.1 j.2 (e j.1 t)
    patchArc := fun j t => (e j.1 t, 0)
    base_continuous := fun j =>
      (halfBandDisk_continuous (F j.1) j.2).comp
        ((e j.1).continuous.prodMk continuous_const)
    patch_continuous := fun j => (e j.1).continuous.prodMk continuous_const
    base_injective := fun j _ _ h => (e j.1).injective
      ((halfBandDisk_fibre (F j.1) j.2 j.2 (_, 0) (_, 0)).mp h).1
    patch_injective := fun j _ _ h => (e j.1).injective (congrArg Prod.fst h)
    base_rim := fun j t => (hD _).mpr (by
      change (F j.1 (e j.1 t, bandDepth j.2 0)).val ∈ sphere (0 : ℂ) 1
      rw [bandDepth_zero]
      cases j.2
      · exact (hR j.1 _ _).mpr (Or.inl rfl)
      · exact (hR j.1 _ _).mpr (Or.inr rfl))
    patch_rim := fun j t => (hE j.1 (e j.1 t, 0)).mpr (Or.inr (Or.inr (Or.inl rfl)))
    base_disjoint := by
      intro j k hne
      apply Set.disjoint_left.mpr
      rintro z ⟨t, ht⟩ ⟨u, hu⟩
      exact Set.disjoint_left.mp (outside_arcs_disjoint F hd hne) ⟨e j.1 t, ht⟩ ⟨e k.1 u, hu⟩
  }
  obtain ⟨G, hGb, hGp⟩ := exists_familyAttachment_disk P
  obtain ⟨Q, hQb, hQp⟩ := exists_band_attachment_reindex F P e (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨Q.trans G, ?_, ?_⟩
  · intro x
    change (G (Q (leftPoint _ _ x))).val ∈ sphere (0 : Plane) 1 ↔ _
    rw [hQb, hGb, hD]
    have hImg (i : ι) (b : Bool) :
        P.baseArc (i, b) '' openParameters = outerBandPoint F i b '' bandLevelInterior (r i) := by
      calc
        _ = outerBandPoint F i b '' ((e i) '' openParameters) :=
          (image_image (outerBandPoint F i b) (e i) openParameters).symm
        _ = _ := congrArg (fun S : Set (LevelInterval (r i)) => outerBandPoint F i b '' S)
          (open_level_image (e i) (he i))
    constructor
    · rintro ⟨hx, hh⟩
      exact ⟨hx, fun i b h => hh (i, b) ((hImg i b).symm ▸ h)⟩
    · rintro ⟨hx, hh⟩
      exact ⟨hx, fun j h => hh j.1 j.2 ((hImg j.1 j.2) ▸ h)⟩
  · intro i b t u
    change (G (Q (rightPoint _ _ ⟨i, b, t, u⟩))).val ∈ sphere (0 : Plane) 1 ↔ _
    rw [hQp, hGp]
    change (E i (t, u)).val ∈ sphere (0 : Plane) 1 ∧
      (t, u) ∉ (fun v : unitInterval => (e i v, (0 : unitInterval))) '' openParameters ↔ _
    rw [hE i]
    constructor
    · rintro ⟨ht | ht | hu | hu, hn⟩
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · by_cases ht₀ : t.val = -r i
        · exact Or.inl ht₀
        by_cases ht₁ : t.val = r i
        · exact Or.inr (Or.inl ht₁)
        have hm : t ∈ e i '' openParameters := (open_level_image (e i) (he i)).symm ▸
          (show t ∈ bandLevelInterior (r i) from ⟨ht₀, ht₁⟩)
        obtain ⟨v, hv, he'⟩ := hm
        exact (hn ⟨v, hv, Prod.ext he' hu.symm⟩).elim
      · exact Or.inr (Or.inr hu)
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr h2))
      · rintro ⟨v, hv, he'⟩
        have ht : e i v = t := congrArg Prod.fst he'
        have hu : (0 : unitInterval) = u := congrArg Prod.snd he'
        have hm : t ∈ bandLevelInterior (r i) :=
          (open_level_image (e i) (he i)) ▸ (show t ∈ e i '' openParameters from ⟨v, hv, ht⟩)
        rcases h with h0 | h1 | h2
        · exact hm.1 h0
        · exact hm.2 h1
        · exact zero_ne_one (hu.trans h2)

end Bolza.CutMeshPlanarNormalBandSourceDisk
