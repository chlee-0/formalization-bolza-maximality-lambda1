/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorRimProjection
public import Bolza.CutMeshPlanarNormalChamberAttachArc

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorRimUnique

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint)
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberAttachArc CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks
open G4AnnulusBandRimRetraction G4AnnulusSectorRimProjection

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

theorem sector_lift_at_round_point (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (u : unitInterval) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (he : sectorFrontPoint A j u = z) :
    A.attach.baseArc j u = leftPoint _ _ (⟨z, sphere_subset_closedBall hz⟩ : Disk) := by
  let w : Disk := ⟨z, sphere_subset_closedBall hz⟩
  have hproj : CutMeshPlanarNormalBandAttachment.attachedBandMap F hR (A.attach.baseArc j u) =
      includeComplex (sectorFrontPoint A j u) := A.projection j u
  rw [he] at hproj
  exact (attachedBand_back_exact F hR _ w).mp
    (hproj.trans (roundSphereBack_eq_front_on_rim w hz).symm)

theorem sector_retraction_at_round_point (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (u : unitInterval) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (he : sectorFrontPoint A j u = z) :
    (bandRetraction F (A.attach.baseArc j u)).val = z := by
  rw [sector_lift_at_round_point A j u hz he, bandRetraction_left]

theorem sector_retraction_off_bands (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval) {z : ℂ}
    (hz : ∀ i, z ∉ closedBand (p i) (q i) (r i))
    (he : (bandRetraction F (A.attach.baseArc j u)).val = z) :
    sectorFrontPoint A j u = z := by
  rcases (sectorBandRetraction_cases A hlevel j u).2 with h | ⟨i, bit, t, d, _, hw, _⟩
  · exact h.symm.trans he
  · have h : (outerBandPoint F i bit t).val = z :=
      (congrArg (fun w : Disk => w.val) hw).symm.trans he
    exact (hz i (h ▸ (F i (t, CutMeshPlanarNormalBandDepth.bandDepth bit 0)).property)).elim

/-- A point of the old rim outside the closed bands has at most one
sector and one parameter above it under the retraction. -/
theorem sector_retraction_unique_off_bands (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    {j k : ChamberSector orders} {u w : unitInterval} {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) (hband : ∀ i, z ∉ closedBand (p i) (q i) (r i))
    (hu : (bandRetraction F (A.attach.baseArc j u)).val = z)
    (hw : (bandRetraction F (A.attach.baseArc k w)).val = z) : j = k ∧ u = w := by
  have h := (sector_lift_at_round_point A j u hz (sector_retraction_off_bands A hlevel j u hband hu)).trans
    (sector_lift_at_round_point A k w hz (sector_retraction_off_bands A hlevel k w hband hw)).symm
  have hj : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (A.attach.base_disjoint hne) (mem_range_self u) ⟨w, h.symm⟩
  subst k
  exact ⟨rfl, A.attach.base_injective j h⟩

end Bolza.G4AnnulusSectorRimUnique
