/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverFiniteCrosscut
public import Bolza.G4TorusSidesSupportedHomotopy
public import Bolza.PaperSkeleton.Geodesics
import Bolza.G4TorusSidesNativeCrosscut

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverSingleDiskPosition

open Set Metric Topology TauCeti PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy
open G4TorusSidesCrosscutRim
open G4AmbientCoverFiniteCrosscut (exists_finite_contact_crosscut)
open G4TorusSidesNativeCrosscut (exists_supported_crosscut_replacement)
open G4TorusSidesSupportedHomotopy (freeHomotopic_of_disk_support)

private def diskMap {X : Surface} {O : Set ℂ} (F : O → X.carrier)
    (hD : Disk ⊆ O) (z : Disk) : X.carrier := F ⟨z.val, hD z.property⟩

private def diskChart {X : Surface} {O : Set ℂ} {F : O → X.carrier}
    (hF : IsOpenEmbedding F) (hD : Disk ⊆ O) : Disk ≃ₜ range (diskMap F hD) := by
  letI compactDisk : CompactSpace Disk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hc : Continuous (diskMap F hD) :=
    hF.continuous.comp ((continuous_subtypeVal : Continuous (Subtype.val : Disk → ℂ)).subtype_mk _)
  have hi : Function.Injective (diskMap F hD) := by
    intro z w h
    have he : (⟨z.val, hD z.property⟩ : O) = ⟨w.val, hD w.property⟩ :=
      hF.injective h
    exact Subtype.ext (congrArg (Subtype.val : O → ℂ) he)
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph

private theorem finite_native_contacts {X : Surface} {K : Set X.carrier}
    {O T : Set ℂ} (F : O → X.carrier)
    (h : (T ∩ ((Subtype.val : O → ℂ) '' (F ⁻¹' K))).Finite) :
    {y | ∃ z : O, z.val ∈ T ∧ F z = y ∧ y ∈ K}.Finite := by
  have hi : Function.Injective (Subtype.val : O → ℂ) := Subtype.val_injective
  have hfin := h.preimage hi.injOn
  apply (hfin.image F).subset
  rintro y ⟨z, hz, rfl, hy⟩
  exact ⟨z, ⟨hz, ⟨z, hy, rfl⟩⟩, rfl⟩

/-- A single moving crosscut can be replaced in finite position when
its disk contains all old contacts and both ends avoid the fixed loop. -/
theorem exists_finite_position_of_single_disk {X : Surface} {x : X.carrier}
    (p : Path x x) (ξ : SimpleGeodesic X)
    {O : Set ℂ} (hO : IsOpen O) (F : O → X.carrier) (hF : IsOpenEmbedding F)
    (hD : Disk ⊆ O) {a b : ℂ} (u : Path a b)
    (hu : u.IsCrosscut (ball (0 : ℂ) 1))
    (htrace : range p ∩ (F '' ((Subtype.val : O → ℂ) ⁻¹' Disk)) =
      F '' ((Subtype.val : O → ℂ) ⁻¹' range u))
    (hcontacts : range p ∩ range ξ.path ⊆ F '' ((Subtype.val : O → ℂ) ⁻¹' Disk))
    (ha : F ⟨u 0, hD (cut_subset_disk hu (mem_range_self 0))⟩ ∉ range ξ.path)
    (hb : F ⟨u 1, hD (cut_subset_disk hu (mem_range_self 1))⟩ ∉ range ξ.path) :
    ∃ H : X.carrier ≃ₜ X.carrier, FreeHomotopic X p (p.map H.continuous) ∧
      (range (p.map H.continuous) ∩ range ξ.path).Finite := by
  let A := range (diskMap F hD)
  let D : Disk ≃ₜ A := diskChart hF hD
  have hA : A = F '' ((Subtype.val : O → ℂ) ⁻¹' Disk) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z.val, hD z.property⟩, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.val, hz⟩, rfl⟩
  obtain ⟨w, hw, hfin⟩ := exists_finite_contact_crosscut ξ.path ξ.simple hO F hF hD u hu ha hb
  obtain ⟨H, hrep, hfix⟩ := exists_supported_crosscut_replacement D u w hu hw
  refine ⟨H, freeHomotopic_of_disk_support D H hfix p, ?_⟩
  apply (finite_native_contacts F hfin).subset
  rintro y ⟨⟨j, hj⟩, hy⟩
  change H (p j) = y at hj
  have hP : p j ∈ A := by
    by_contra hn
    have hPy := (hfix _ hn).symm.trans hj
    have hpK : p j ∈ range ξ.path := by rwa [hPy]
    exact hn (hA.symm.subset (hcontacts ⟨mem_range_self j, hpK⟩))
  have hm : p j ∈ F '' ((Subtype.val : O → ℂ) ⁻¹' range u) :=
    htrace.subset ⟨mem_range_self j, hA.subset hP⟩
  obtain ⟨z, ⟨k, hk⟩, hz⟩ := hm
  let l : O := ⟨w k, hD (cut_subset_disk hw (mem_range_self k))⟩
  refine ⟨l, mem_range_self k, ?_, hy⟩
  have hzu : F ⟨u k, hD (cut_subset_disk hu (mem_range_self k))⟩ = p j :=
    (congrArg F (Subtype.ext hk)).trans hz
  have hvalue := hrep k
  change H (F ⟨u k, hD (cut_subset_disk hu (mem_range_self k))⟩) = F l at hvalue
  rw [hzu, hj] at hvalue
  exact hvalue.symm

end Bolza.G4AmbientCoverSingleDiskPosition
