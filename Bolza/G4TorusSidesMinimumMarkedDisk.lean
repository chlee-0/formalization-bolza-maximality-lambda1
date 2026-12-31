/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesContactMinimum
public import Bolza.G4AnnulusMarkedDiskPosition
import Bolza.G4TorusSidesNativePositionBound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesMinimumMarkedDisk

open Set Topology PaperSkeleton.Model
open G4AnnulusMarkedDiskPosition (MarkedDisk)
open G4TorusSidesContactMinimum G4TorusSidesNativePositionBound

private theorem contacts_outside_fixed_region {Y : Type*} [TopologicalSpace Y]
    {K L I : Set Y} (H : Y ≃ₜ Y) (hfix : ∀ w ∉ I, H w = w) :
    (H '' K ∩ L) \ I = (K ∩ L) \ I := by
  ext w
  constructor
  · rintro ⟨⟨⟨v, hv, he⟩, hwL⟩, hwI⟩
    have hw := H.injective (he.trans (hfix w hwI).symm)
    exact ⟨⟨hw ▸ hv, hwL⟩, hwI⟩
  · rintro ⟨⟨hw, hwL⟩, hwI⟩
    exact ⟨⟨⟨w, hw, hfix w hwI⟩, hwL⟩, hwI⟩

private theorem interior_count_le_of_total_count_le {Y : Type*} {C C' I : Set Y}
    (hf : C.Finite) (hf' : C'.Finite) (hout : C' \ I = C \ I)
    (hle : C.ncard ≤ C'.ncard) : (C ∩ I).ncard ≤ (C' ∩ I).ncard := by
  have hsum := (ncard_inter_add_ncard_sdiff_eq_ncard C I hf).trans_le
    (hle.trans_eq (ncard_inter_add_ncard_sdiff_eq_ncard C' I hf').symm)
  rw [hout] at hsum
  exact Nat.le_of_add_le_add_right hsum

/-- At a finite contact minimum, every jointly marked disk has at most
one interior contact. The boundary and exterior counts are preserved
when putting the two crosscuts in single-contact position. -/
theorem marked_disk_interior_contacts_subsingleton {X : Surface} {A K : Set X.carrier}
    {x : X.carrier} (p : Path x x) (D : MarkedDisk (X := X) (range p) K A)
    (hfinite : (range p ∩ K).Finite) (hmin : IsContactMinimum p K) :
    ((range p ∩ K) ∩ interior A).Subsingleton := by
  obtain ⟨H, hfix, hclass, hsmall⟩ := exists_supported_single_contact_position p D
  let C := range p ∩ K
  let C' := range (p.map H.continuous) ∩ K
  let I := interior A
  have hout : C' \ I = C \ I := by
    change (range (p.map H.continuous) ∩ K) \ I = C \ I
    rw [show range (p.map H.continuous) = H '' range p from range_comp H p]
    exact contacts_outside_fixed_region H hfix
  have hnew : (C' ∩ I).Finite := hsmall.finite
  have houtfin : (C' \ I).Finite := by
    rw [hout]
    exact hfinite.subset sdiff_subset
  have hfinite' : C'.Finite := by
    have h := houtfin.union hnew
    rwa [sdiff_union_inter] at h
  have hcount : (C ∩ I).ncard ≤ (C' ∩ I).ncard :=
    interior_count_le_of_total_count_le hfinite hfinite' hout (hmin H hclass hfinite')
  have hnewOne : (C' ∩ I).ncard ≤ 1 :=
    (ncard_le_one_iff hnew).mpr (fun {y z} hy hz => hsmall hy hz)
  intro y hy z hz
  exact (ncard_le_one_iff (hfinite.inter_of_left I)).mp (hcount.trans hnewOne) hy hz

end Bolza.G4TorusSidesMinimumMarkedDisk
