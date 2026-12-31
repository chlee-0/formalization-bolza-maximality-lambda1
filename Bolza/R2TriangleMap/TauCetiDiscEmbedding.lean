/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.PlanarDomain
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Embed the topological disc in the triangle's original complex coordinate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.TauCetiDiscEmbedding

open Metric Set Topology
open scoped UpperHalfPlane
open Bolza.R2TriangleMap.HalfSector
open Bolza.R2TriangleMap.PlanarDomain

/-- The inclusion of the closed triangle in the original complex plane. -/
def ambient (p : positiveHalf) : ℂ := ((p : ℍ) : ℂ)

theorem isEmbedding_ambient : IsEmbedding ambient :=
  UpperHalfPlane.isEmbedding_coe.comp IsEmbedding.subtypeVal

theorem continuous_ambient : Continuous ambient := isEmbedding_ambient.continuous

/-- Embed a standard closed disc in the original complex plane. -/
def discEmbedding (w : ClosedDisk) : ℂ := ambient (positiveDiskHomeomorph.symm w)

theorem continuous_discEmbedding : Continuous discEmbedding :=
  continuous_ambient.comp positiveDiskHomeomorph.symm.continuous

theorem injective_discEmbedding : Function.Injective discEmbedding :=
  isEmbedding_ambient.injective.comp positiveDiskHomeomorph.symm.injective

theorem isCompact_range_discEmbedding : IsCompact (range discEmbedding) := by
  letI compactClosedDisk : CompactSpace ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact isCompact_range continuous_discEmbedding

theorem isClosedEmbedding_discEmbedding : IsClosedEmbedding discEmbedding := by
  letI compactClosedDisk : CompactSpace ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact continuous_discEmbedding.isClosedEmbedding injective_discEmbedding

def discInterior : Set ClosedDisk := Subtype.val ⁻¹' ball (0 : ℂ) 1

theorem image_val_discInterior :
    (Subtype.val : ClosedDisk → ℂ) '' discInterior = ball (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, ball_subset_closedBall hz⟩, hz, rfl⟩

/-- Density is in the subtype topology on the closed disc. -/
theorem closure_discInterior : closure discInterior = univ := by
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image discInterior,
    image_val_discInterior, closure_ball (0 : ℂ) one_ne_zero]
  exact Set.eq_univ_of_forall fun w => w.property

theorem mem_openTriangle_discEmbedding_iff (w : ClosedDisk) :
    discEmbedding w ∈ openTriangle ↔ (w : ℂ) ∈ ball (0 : ℂ) 1 := by
  simpa [discEmbedding, ambient] using
    (mem_openTriangle_iff (positiveDiskHomeomorph.symm w))

/-- Replaces the private `PlanarDomain.openTriangle_image` with the needed shape. -/
theorem image_discInterior : discEmbedding '' discInterior = openTriangle := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_openTriangle_discEmbedding_iff w).mpr hw
  · intro hz
    let w : ℍ := ⟨z, hz.1⟩
    have hw : w ∈ positiveHalf := mem_positiveHalf_of_openTriangle hz
    let p : positiveHalf := ⟨w, hw⟩
    refine ⟨positiveDiskHomeomorph p, ?_, ?_⟩
    · exact (mem_openTriangle_iff p).mp hz
    · simp only [discEmbedding, Homeomorph.symm_apply_apply] <;> rfl

theorem closure_openTriangle_eq_range_discEmbedding :
    closure openTriangle = range discEmbedding := by
  calc
    closure openTriangle = closure (discEmbedding '' discInterior) :=
      congrArg closure image_discInterior.symm
    _ = discEmbedding '' closure discInterior :=
      isClosedEmbedding_discEmbedding.closure_image_eq discInterior
    _ = range discEmbedding := by rw [closure_discInterior, Set.image_univ]

theorem range_discEmbedding_eq_range_ambient : range discEmbedding = range ambient := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨positiveDiskHomeomorph.symm w, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨positiveDiskHomeomorph p, ?_⟩
    simp [discEmbedding]

theorem closure_openTriangle_eq_range_ambient :
    closure openTriangle = range ambient :=
  closure_openTriangle_eq_range_discEmbedding.trans range_discEmbedding_eq_range_ambient

/-- A point of the closed disc lies on the circle exactly when it is outside
the open disc. -/
theorem closedDisk_sphere_iff_not_ball (w : ClosedDisk) :
    (w : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (w : ℂ) ∉ ball (0 : ℂ) 1 := by
  have hle : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.property
  rw [mem_sphere_zero_iff_norm, mem_ball_zero_iff]
  exact ⟨fun heq hlt => hlt.ne heq, fun hnlt => le_antisymm hle (not_lt.mp hnlt)⟩

end Bolza.R2TriangleMap.TauCetiDiscEmbedding
