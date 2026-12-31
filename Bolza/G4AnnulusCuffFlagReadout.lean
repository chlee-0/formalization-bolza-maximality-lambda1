/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorTreeCutRim
public import Bolza.G4AnnulusSectorRimUnique
public import Bolza.G4AnnulusSectorTurn
public import Bolza.G4AnnulusCuffOpenCompression
public import Bolza.CutMeshPlanarNormalRimEndpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffFlagReadout

open Set Metric Topology Convexity Function
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalRim
open G4AnnulusCuffOpenCompression G4AnnulusSectorRimProjection G4AnnulusSectorRimUnique
open G4AnnulusSectorTreeCutRim G4AnnulusSectorTurn

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- The original cuff parameter on the sector frontier stays the
original cuff parameter after retraction, including its two flags. -/
theorem cuffSlot_retracted_parameter
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval → unitInterval) (s : RetainedSlot M removed)
    (hread : ∀ t, sectorFrontPoint A j (u t) = roundSlot R E hE s (edgeInterval.symm t))
    (t : unitInterval) :
    sectorTreeCutRim R E A hlevel j (u t) = cutSide R removed s.val (edgeInterval.symm t) :=
  (sectorTreeCutRim_slot_iff hE A hlevel j (u t) s (edgeInterval.symm t)).mpr
    (sector_retraction_at_round_point A j (u t) (roundSlot_mem_sphere R E hE s _) (hread t))

theorem cuffSlot_retracted_flag
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval → unitInterval) (s : RetainedSlot M removed)
    (hread : ∀ t, sectorFrontPoint A j (u t) = roundSlot R E hE s (edgeInterval.symm t))
    (i : Fin 2) :
    sectorTreeCutRim R E A hlevel j (u (edgeInterval (StdSimplex.single i))) = endPoint R (s, i) := by
  unfold endPoint
  exact (cuffSlot_retracted_parameter hE A hlevel j u s hread _).trans
    (congrArg (cutSide R removed s.val) (edgeInterval.symm_apply_apply _))

/-- The original slot midpoint has a strictly interior angle in the
real turn of its selected cuff sector. -/
theorem cuffSlot_midpoint_in_open_angle (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (u : unitInterval → unitInterval)
    (hc : Continuous u) (hi : Injective u) (a d : unitInterval)
    (hI : range (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j ∘ u) = Icc a d) :
    (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j ∘ u) (edgeInterval midpoint) ∈ Ioo a d := by
  let f := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j ∘ u
  have hf : Continuous f := (sectorTurn_continuous (orders j.1).marks j.2).comp
    ((A.angleChart j).continuous.comp hc)
  have hfi : Injective f := (sectorTurn_strictMono (orders j.1).marks j.2).injective.comp
    ((A.angleChart j).injective.comp hi)
  have hb (t : unitInterval) : a ≤ f t ∧ f t ≤ d := by
    have ht : f t ∈ range f := mem_range_self _
    rw [show range f = Icc a d from hI] at ht
    exact ht
  have h₀ : edgeInterval midpoint ≠ 0 := fun h =>
    midpoint_ne_endpoint 0 (edgeInterval.injective (h.trans edgeInterval_single_zero.symm))
  have h₁ : edgeInterval midpoint ≠ 1 := fun h =>
    midpoint_ne_endpoint 1 (edgeInterval.injective (h.trans edgeInterval_single_one.symm))
  exact open_value_between hf hfi hb h₀ h₁

end Bolza.G4AnnulusCuffFlagReadout
