/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorFold

/-! The sector as two copies of a disk, with a common boundary in the quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorDisk

open Metric Topology
open scoped UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.DiskModel
open Bolza.R2EOctagonBelyiSide.SectorFold
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary)
open Bolza.R2EOctagonBelyiSide.SectorReflection (mirror mirror_re mirror_mem_sector)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)

def toDisk (z : doubledSector) : closedBall (0 : ℂ) 1 :=
  diskModel ⟨fold z, fold_mem_triangle z.property⟩

theorem toDisk_continuous : Continuous toDisk :=
  diskModel.continuous.comp
    ((fold_continuous.comp IsEmbedding.subtypeVal.continuous).subtype_mk
      (fun z => fold_mem_triangle z.property))

theorem toDisk_eq_iff (z w : doubledSector) :
    toDisk z = toDisk w ↔ (z : ℍ) = (w : ℍ) ∨ mirror (z : ℍ) = (w : ℍ) := by
  change diskModel ⟨fold z, fold_mem_triangle z.property⟩ =
    diskModel ⟨fold w, fold_mem_triangle w.property⟩ ↔ _
  rw [diskModel.injective.eq_iff, Subtype.ext_iff]
  exact fold_eq_iff z w

theorem toDisk_circle_iff (z : doubledSector) :
    (toDisk z : ℂ) ∈ sphere 0 1 ↔ (z : ℍ).re = 0 ∨ boundary z := by
  exact (diskModel_frontier_iff _).trans (fold_frontier_iff z.property)

theorem toDisk_has_positive_lift (w : closedBall (0 : ℂ) 1) :
    ∃ z : doubledSector, 0 ≤ (z : ℍ).re ∧ toDisk z = w := by
  obtain ⟨z, hz, hR, he⟩ := fold_surjective_positive (diskModel.symm w)
  refine ⟨⟨z, hz⟩, hR, ?_⟩
  change diskModel ⟨fold z, fold_mem_triangle hz⟩ = w
  rw [show (⟨fold z, fold_mem_triangle hz⟩ : triangle) = diskModel.symm w from Subtype.ext he,
    diskModel.apply_symm_apply]

theorem toDisk_has_negative_lift (w : closedBall (0 : ℂ) 1) :
    ∃ z : doubledSector, (z : ℍ).re ≤ 0 ∧ toDisk z = w := by
  obtain ⟨z, hz, he⟩ := toDisk_has_positive_lift w
  let z' : doubledSector := ⟨mirror (z : ℍ), mirror_mem_sector z.property⟩
  have hz' : (z' : ℍ).re ≤ 0 := by
    change (mirror (z : ℍ)).re ≤ 0
    rw [mirror_re]
    exact neg_nonpos.mpr hz
  have hf : toDisk z = toDisk z' := (toDisk_eq_iff z z').mpr (Or.inr rfl)
  exact ⟨z', hz', hf.symm.trans he⟩

end Bolza.R2EOctagonBelyiSide.SectorDisk
