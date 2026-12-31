/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTailCoordinates
public import Bolza.CutMeshPlanarNormalBandAttachment
import Bolza.CutMeshPlanarNormalCappedPatchRange
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchRange

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalCappedPatchRange CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalSphereCapInversion
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankTargetOverlap

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- The ranges of the closed chamber charts together with the back
disk and the bands exhaust the exact complement of the same four caps.
Empty chambers need no source patch. -/
theorem four_bank_chamber_patch_range (B : FourBankChambers T removed) :
    let J := ForestLabel T removed
    let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
    let P := m ∘ B.left
    let Q := m ∘ B.right
    let w := fun i => (B.window i).width
    let C := {s : J → Bool // (strictChamber P Q w s).Nonempty}
    let K := ⋃ i, interior (B.cap i)
    ∀ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i)))
      (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
      (f : C → unitInterval × unitInterval → ℂ)
      (_ : ∀ s, range (f s) = chamberClosure B s.val \ K),
      range (attachedBandMap F hR) ∪ (⋃ s, range (includeComplex ∘ f s)) =
        (⋃ i, includeComplex '' interior (B.cap i))ᶜ := by
  intro J m P Q w C K F hR f hf
  have hne (j : J) : P j ≠ Q j := fun h =>
    (B.pairSlots j).1 (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective h))
  have himages : (⋃ s, range (includeComplex ∘ f s)) =
      includeComplex '' (⋃ s : J → Bool, chamberClosure B s \ K) := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := mem_iUnion.mp hz
      rw [range_comp, hf] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact ⟨x, mem_iUnion.mpr ⟨s.val, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      have hn : (strictChamber P Q w s).Nonempty := by
        by_contra hn
        have he : chamberClosure B s = ∅ := by
          change closure (strictChamber P Q w s) = ∅
          rw [not_nonempty_iff_eq_empty.mp hn, closure_empty]
        exact (notMem_empty _) (he ▸ hs.1)
      let j : C := ⟨s, hn⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [range_comp, hf j]
      exact mem_image_of_mem _ hs
  rw [himages, attachedBand_range, union_assoc, ← image_union]
  exact capped_sphere_patch_cover P Q w (fun j => (B.window j).positive) hne
    B.chamber B.cap (fun i => (B.capProperties i).2.2.2.1)

/-- Different chambers have disjoint patch interiors and boundaries
in the target. Thus chamber-to-chamber fibre comparisons only need
the charts over a single sign vector. -/
theorem four_bank_distinct_chamber_images (B : FourBankChambers T removed)
    {s t : ForestLabel T removed → Bool} (hne : s ≠ t) :
    Disjoint (includeComplex '' chamberClosure B s) (includeComplex '' chamberClosure B t) := by
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  exact Set.disjoint_image_of_injective
    (fun _ _ h => OnePoint.coe_eq_coe.mp h)
    (strictChamber_closure_disjoint (m ∘ B.left) (m ∘ B.right) (fun i => (B.window i).width)
      (fun j => (B.window j).positive) hne)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchRange
