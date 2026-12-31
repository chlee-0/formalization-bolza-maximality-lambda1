/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchData
public import Bolza.CutMeshPlanarNormalBandAttachment
import Bolza.CutMeshPlanarNormalChamberPatchPieces
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTargetOverlap

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open HighSystoleGeometryBetaFourBankChambers
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalCappedPatchRange CutMeshPlanarNormalChamberPatchPieces
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- Closed target chamber for a sign label on the actual four-bank mesh. -/
abbrev chamberClosure (B : FourBankChambers T removed) (s : ForestLabel T removed → Bool) : Set ℂ :=
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  closure (strictChamber (m ∘ B.left) (m ∘ B.right) (fun i => (B.window i).width) s)

private theorem cap_in_chamber_iff (B : FourBankChambers T removed)
    (s : ForestLabel T removed → Bool) {z : ℂ} (hz : z ∈ chamberClosure B s)
    (i : Fin (boundaryCount D.incident k)) (hi : z ∈ interior (B.cap i)) :
    s = B.chamber i := by
  by_contra he
  let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
  have hd := strictChamber_closure_disjoint (m ∘ B.left) (m ∘ B.right)
    (fun j => (B.window j).width) (fun j => (B.window j).positive) he
  exact disjoint_left.mp hd hz (interior_subset ((B.capProperties i).2.2.2.1 (interior_subset hi)))

/-- The labelled chamber loses exactly the interior of its own cap. -/
theorem four_bank_chamber_cap_complement (B : FourBankChambers T removed)
    (i : Fin (boundaryCount D.incident k)) :
    chamberClosure B (B.chamber i) \ (⋃ j, interior (B.cap j)) =
      chamberClosure B (B.chamber i) \ interior (B.cap i) := by
  ext z
  constructor
  · rintro ⟨hz, hnone⟩
    exact ⟨hz, fun h => hnone (mem_iUnion.mpr ⟨i, h⟩)⟩
  · rintro ⟨hz, hi⟩
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    have he := B.chamber.injective (cap_in_chamber_iff B (B.chamber i) hz j hj)
    exact hi (he.symm ▸ hj)

/-- Every unlabelled chamber remains filled. -/
theorem four_bank_unlabelled_chamber_complement (B : FourBankChambers T removed)
    (s : ForestLabel T removed → Bool) (hn : s ∉ range B.chamber) :
    chamberClosure B s \ (⋃ j, interior (B.cap j)) = chamberClosure B s := by
  ext z
  constructor
  · exact And.left
  · intro hz
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact hn ⟨i, (cap_in_chamber_iff B s hz i hi).symm⟩

/-- The exact target overlap of the back and half-band attachment
with a nonempty chamber is its full outer frontier. -/
theorem four_bank_attachment_hits_iff (B : FourBankChambers T removed) :
    let J := ForestLabel T removed
    let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
    let P := m ∘ B.left
    let Q := m ∘ B.right
    let w := fun i => (B.window i).width
    ∀ (F : ∀ i : J, (LevelInterval (w i) × unitInterval) ≃ₜ ↥(closedBand (P i) (Q i) (w i)))
      (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
      (s : J → Bool) (_ : (strictChamber P Q w s).Nonempty) {z : ℂ}
      (_ : z ∈ chamberClosure B s),
      includeComplex z ∈ range (attachedBandMap F hR) ↔ z ∈ frontier (chamberClosure B s) := by
  intro J m P Q w F hR s hs z hz
  have hwidth (i : J) : 0 < w i := (B.window i).positive
  have hne (i : J) : P i ≠ Q i := fun h => (B.pairSlots i).1
    (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective h))
  have hcl : chamberClosure B s ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (fun _ h => h.1) isClosed_closedBall
  have hint : interior (chamberClosure B s) ⊆ ball (0 : ℂ) 1 := by
    rw [← interior_closedBall _ one_ne_zero]
    exact interior_mono hcl
  rw [attachedBand_range]
  constructor
  · intro h
    refine ⟨subset_closure hz, ?_⟩
    intro hi
    rcases h with hb | ⟨v, hv, he⟩
    · rw [roundSphereBack_range] at hb
      exact hb (mem_image_of_mem _ (hint hi))
    · obtain rfl := OnePoint.coe_eq_coe.mp he
      obtain ⟨i, hb⟩ := mem_iUnion.mp hv
      exact disjoint_left.mp (band_disjoint_chamber_interior P Q w hne i s) hb hi
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp (frontierPiece_cover F s hwidth hne hs h)
    rcases j with _ | ⟨i, b⟩
    · left
      rw [roundSphereBack_range]
      rintro ⟨v, hv, he⟩
      have hvz : v = z := OnePoint.coe_eq_coe.mp he
      have hball : z ∈ ball (0 : ℂ) 1 := hvz ▸ hv
      exact ((mem_ball.mp hball).ne (mem_sphere.mp (show z ∈ sphere (0 : ℂ) 1 from hj)))
    · right
      have hj' : z ∈ halfBand (F i) b ∩ CutMeshPlanarNormalChamberEnds.bandEnd (P i) (Q i) (w i) (s i) := hj
      exact mem_image_of_mem _ (mem_iUnion.mpr ⟨i,
        CutMeshPlanarNormalChamberEnds.bandEnd_subset_band (P i) (Q i) (hwidth i) (s i) hj'.2⟩)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTargetOverlap
