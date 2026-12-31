/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusBandRimRetraction
public import Bolza.CutMeshPlanarNormalChamberSourceDisk
public import Bolza.CutMeshPlanarNormalBandChamberRim
import all Bolza.CutMeshPlanarNormalSphereDisks

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusSectorRimProjection

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandChamberRim CutMeshPlanarNormalBandDepth
open CutMeshPlanarNormalBandSourceDisk CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks
open G4AnnulusBandRimRetraction

variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

def sectorFrontPoint (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (u : unitInterval) : ℂ :=
  ((orders j.1).chart (circlePoint (A.angleChart j u).val)).val

private theorem sectorFrontPoint_mem_closure (A : ChamberSourceDisk hR orders capped)
    (j : ChamberSector orders) (u : unitInterval) :
    sectorFrontPoint A j u ∈ closure (strictChamber p q r j.1.val) := by
  have h : sectorFrontPoint A j u ∈ closure (closure (strictChamber p q r j.1.val)) :=
    frontier_subset_closure (((orders j.1).chart (circlePoint (A.angleChart j u).val)).property)
  simpa only [closure_closure] using h

/-- The original-rim projection of a sector is the round part of the
frontier, with each transverse half-side sent to its own outer end. -/
theorem sectorBandRetraction_cases (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (j : ChamberSector orders) (u : unitInterval) :
    let z := sectorFrontPoint A j u
    let w := bandRetraction F (A.attach.baseArc j u)
    w.val ∈ sphere (0 : ℂ) 1 ∧
      (w.val = z ∨ ∃ (i : ι) (bit : Bool) (t : LevelInterval (r i)) (d : unitInterval),
        (t.val = -r i ∨ t.val = r i) ∧ w = outerBandPoint F i bit t ∧
        z = (F i (t, bandDepth bit d)).val) := by
  let z := sectorFrontPoint A j u
  have hz : z ∈ closure (strictChamber p q r j.1.val) := sectorFrontPoint_mem_closure A j u
  have hproj := A.projection j u
  change attachedBandMap F hR (A.attach.baseArc j u) = includeComplex z at hproj
  obtain ⟨rep, hrep⟩ := Quot.exists_rep (A.attach.baseArc j u)
  rw [← hrep] at hproj
  change (bandRetraction F (A.attach.baseArc j u)).val ∈ sphere (0 : ℂ) 1 ∧ _
  rw [← hrep]
  rcases rep with w | ⟨i, bit, t, d⟩
  · have hsub : strictChamber p q r j.1.val ⊆ closedBall (0 : ℂ) 1 := fun _ h => h.1
    let w₀ : Disk := ⟨z, closure_minimal hsub isClosed_closedBall hz⟩
    have he : roundSphereFront w₀ = roundSphereBack w := hproj.symm
    obtain ⟨s, hs, hw⟩ := (roundSphere_cross w₀ w).mp he
    have hwR : w.val ∈ sphere (0 : ℂ) 1 := by
      rw [hw]
      exact s.property
    exact ⟨hwR, Or.inl (congrArg (fun x : Disk => x.val) (hw.trans hs.symm))⟩
  · have he : includeComplex (F i (t, bandDepth bit d)).val = includeComplex z := hproj
    have he' := OnePoint.coe_eq_coe.mp he
    have ht := band_level_of_chamber_contact F hlevel j.1.val j.1.property i t
      (bandDepth bit d) (he'.symm ▸ hz)
    exact ⟨outerBandPoint_on_rim F hR i bit t, Or.inr ⟨i, bit, t, d, ht, rfl, he'.symm⟩⟩

/-- No projected sector parameter can land in the open level window
of an original half-band side. The two transverse ends are allowed. -/
theorem sectorBandRetraction_avoids_open_band (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (j : ChamberSector orders) (u : unitInterval) (i : ι) (bit : Bool)
    (t : LevelInterval (r i)) (ht : t ∈ bandLevelInterior (r i)) :
    bandRetraction F (A.attach.baseArc j u) ≠ outerBandPoint F i bit t := by
  intro he
  have hcases := (sectorBandRetraction_cases A hlevel j u).2
  rcases hcases with h | ⟨k, bit', t', _, ht', hw, _⟩
  · have hz := sectorFrontPoint_mem_closure A j u
    have hw : (F i (t, bandDepth bit 0)).val = sectorFrontPoint A j u :=
      (congrArg (fun w : Disk => w.val) he).symm.trans h
    rcases band_level_of_chamber_contact F hlevel j.1.val j.1.property i t
        (bandDepth bit 0) (hw.symm ▸ hz) with h | h
    · exact ht.1 h
    · exact ht.2 h
  · have hval : (F i (t, bandDepth bit 0)).val = (F k (t', bandDepth bit' 0)).val :=
      congrArg (fun w : Disk => w.val) (he.symm.trans hw)
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) (F i (t, bandDepth bit 0)).property
        (hval.symm ▸ (F k (t', bandDepth bit' 0)).property)
    subst k
    have hlev : t.val = t'.val :=
      (hlevel i t (bandDepth bit 0)).symm.trans
        ((congrArg (chordSide (p i) (q i)) hval).trans (hlevel i t' (bandDepth bit' 0)))
    exact ht'.elim (fun h => ht.1 (hlev.trans h)) (fun h => ht.2 (hlev.trans h))

end Bolza.G4AnnulusSectorRimProjection
