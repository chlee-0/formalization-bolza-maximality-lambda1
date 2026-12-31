/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorDisk
public import Bolza.R2EOctagonBelyiSide.SectorQuotient

/-! The actual closed geodesic triangle, with its three sides tracked by the disk. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.HalfSector

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.SectorDisk
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SectorQuotient (doubledSector_compact)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_im)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)

def positiveHalf : Set ℍ := doubledSector ∩ {z | 0 ≤ z.re}

abbrev ClosedDisk := closedBall (0 : ℂ) 1

def inSector (z : positiveHalf) : doubledSector := ⟨z, z.property.1⟩

private theorem mirror_eq_of_re_zero {z : ℍ} (hz : z.re = 0) : mirror z = z :=
  UpperHalfPlane.ext_re_im (by rw [mirror_re, hz, neg_zero]) rfl

private theorem positive_disk_injective :
    Function.Injective (fun z : positiveHalf => toDisk (inSector z)) := by
  intro z w h
  apply Subtype.ext
  rcases (toDisk_eq_iff (inSector z) (inSector w)).mp h with hz | hz
  · exact hz
  · change mirror (z : ℍ) = (w : ℍ) at hz
    have hR : 0 ≤ (mirror (z : ℍ)).re := by rw [hz]; exact w.property.2
    rw [mirror_re] at hR
    exact (mirror_eq_of_re_zero (le_antisymm (neg_nonneg.mp hR) z.property.2)).symm.trans hz

private theorem positive_disk_surjective :
    Function.Surjective (fun z : positiveHalf => toDisk (inSector z)) := by
  intro w
  obtain ⟨z, hz, he⟩ := toDisk_has_positive_lift w
  exact ⟨⟨z, z.property, hz⟩, he⟩

theorem positive_disk_bijective :
    Function.Bijective (fun z : positiveHalf => toDisk (inSector z)) :=
  ⟨positive_disk_injective, positive_disk_surjective⟩

def positiveDiskHomeomorph : positiveHalf ≃ₜ ClosedDisk := by
  have hK : IsCompact positiveHalf :=
    doubledSector_compact.inter_right (isClosed_le continuous_const UpperHalfPlane.continuous_re)
  letI compactPositiveHalf : CompactSpace positiveHalf := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun z : positiveHalf => toDisk (inSector z)) :=
    toDisk_continuous.comp (continuous_subtypeVal.subtype_mk fun z => z.property.1)
  exact (Equiv.ofBijective _ positive_disk_bijective)
    |>.toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem positiveDiskHomeomorph_apply (z : positiveHalf) :
    positiveDiskHomeomorph z = toDisk (inSector z) := rfl

theorem positiveDiskHomeomorph_circle_iff (z : positiveHalf) :
    (positiveDiskHomeomorph z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
      (z : ℍ).re = 0 ∨ boundary (z : ℍ) :=
  toDisk_circle_iff (inSector z)

end Bolza.R2TriangleMap.HalfSector
