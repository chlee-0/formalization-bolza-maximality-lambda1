/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
public import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgePairing

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshOverlapSpoke

open Set Model
open CutMeshTriangleBoundary CutTopologyMarkedEdgePairing CutTopologyPairedSpokes
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartBisectorMeasure
open ThinPartFanTriangles ThinPartFanMeasure
open scoped UpperHalfPlane

/-- A contact at an interior point of a spoke in the Dirichlet cell
forces both endpoints onto the same closed overlap. -/
theorem endpoints_mem_overlap_of_open_contact {X : Surface} {x : ℍ} {g : X.group}
    {u v w : ℍ} (hu : u ∈ cell X.group x) (hv : v ∈ cell X.group x)
    (hw : w ∈ openSpoke u v) (hwg : w ∈ cellOverlap X.group x g) :
    u ∈ cellOverlap X.group x g ∧ v ∈ cellOverlap X.group x g := by
  rw [cellOverlap_eq] at hwg ⊢
  let y := (g : ℍ ≃ᵢ ℍ) x
  have hu₀ : cut x y (coordinates u) ≤ 0 := (distance_le_iff_cut u x y).mp (hu g)
  have hv₀ : cut x y (coordinates v) ≤ 0 := (distance_le_iff_cut v x y).mp (hv g)
  have hw₀ : cut x y (coordinates w) = 0 := (distance_eq_iff_cut w x y).mp hwg.2
  change coordinates w ∈ openSegment ℝ (coordinates u) (coordinates v) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, hwt⟩ := hw
  change (1 - t) • coordinates u + t • coordinates v = coordinates w at hwt
  have hsum : (1 - t) * cut x y (coordinates u) + t * cut x y (coordinates v) = 0 := by
    rw [← cut_segment, hwt]
    exact hw₀
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have h₂ : 0 < t := ht.1
  have hue : cut x y (coordinates u) = 0 := by
    by_contra hne
    have hneg := mul_neg_of_pos_of_neg h₁ (lt_of_le_of_ne hu₀ hne)
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos h₂.le hv₀
    exact (add_neg_of_neg_of_nonpos hneg hnonpos).ne hsum
  have hve : cut x y (coordinates v) = 0 := by
    by_contra hne
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos h₁.le hu₀
    have hneg := mul_neg_of_pos_of_neg h₂ (lt_of_le_of_ne hv₀ hne)
    exact (add_neg_of_nonpos_of_neg hnonpos hneg).ne hsum
  exact ⟨⟨hu, (distance_eq_iff_cut u x y).mpr hue⟩,
    ⟨hv, (distance_eq_iff_cut v x y).mpr hve⟩⟩

/-- Common side marks remain consecutive under deck pairing. The conclusion
applies on the receiving overlap before a receiving polygon is selected. -/
theorem paired_openSpoke_disjoint_marks {X : Surface} {x : ℍ} {W : Set ℍ}
    (g : X.group) (hg : g ≠ 1) {u v : ℍ} (hne : u ≠ v)
    (hu : u ∈ cellOverlap X.group x g) (hv : v ∈ cellOverlap X.group x g)
    (hp : (g : ℍ ≃ᵢ ℍ).symm '' (W ∩ cellOverlap X.group x g) =
      W ∩ cellOverlap X.group x g⁻¹)
    (hd : Disjoint W (openSpoke u v)) :
    Disjoint W (openSpoke ((g : ℍ ≃ᵢ ℍ).symm u) ((g : ℍ ≃ᵢ ℍ).symm v)) := by
  let e := (g : ℍ ≃ᵢ ℍ).symm
  have hopen : e '' openSpoke u v = openSpoke (e u) (e v) :=
    paired_open_spoke X x g hg hu hv hne
  apply Set.disjoint_left.mpr
  intro p hpW hpO
  obtain ⟨w, hw, rfl⟩ := hopen.symm ▸ hpO
  have hwS : w ∈ spoke u v := ((openSpoke_eq_sdiff hne).le hw).1
  have hwE := overlap_spoke_subset X.group x g u v hu hv hwS
  have heE : e w ∈ cellOverlap X.group x g⁻¹ :=
    (cellOverlap_paired X.group x g) ▸ mem_image_of_mem e hwE
  have heW : e w ∈ e '' (W ∩ cellOverlap X.group x g) := hp.symm ▸ ⟨hpW, heE⟩
  obtain ⟨w', hw', he⟩ := heW
  exact Set.disjoint_left.mp hd (e.injective he ▸ hw'.1) hw

end Bolza.PaperSkeleton.BersDraft.CutMeshOverlapSpoke
