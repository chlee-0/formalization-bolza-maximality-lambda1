/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusSectorTraceCover
public import Bolza.G4AnnulusSectorTreeCutRim
public import Bolza.G4AnnulusForestSlotCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
public import Bolza.CutMeshPlanarNormalChamberFrontier
import all Bolza.CutMeshPlanarNormalChamberAttachmentFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusForestFlagPlacement

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalBandSourceDisk CutMeshPlanarNormalChamberAttachmentFibres
open CutMeshPlanarNormalChamberEnds CutMeshPlanarNormalChamberFrontier
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalRim CutMeshPlanarNormalSourceDiskForestWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalSphereDisks
open G4AnnulusBandRimRetraction G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide
open G4AnnulusSectorTraceCover G4AnnulusSectorTreeCutRim

local notation "RoundDisk" => PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells.Disk
local notation "PlanarDisk" => PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.Disk

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ PlanarDisk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

private theorem transverse_at_middle_on_frontier
    (hr : ∀ i, 0 < r i)
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i) (s : ChamberIndex p q r) (i : ι) (l : LevelInterval (r i))
    (hz : (F i (l, bandMiddle)).val ∈ frontier (closure (strictChamber p q r s.val)))
    (u : unitInterval) : (F i (l, u)).val ∈ frontier (closure (strictChamber p q r s.val)) := by
  have ht := middle_level_of_chamber_frontier F (fun k t w => ⟨hlevel k t w, hR k t w⟩)
    hd hr hpq s.val s.property i l hz
  subst l
  have hEnd (u : unitInterval) :
      (F i (extremeLevel (hr i) (s.val i), u)).val ∈ bandEnd (p i) (q i) (r i) (s.val i) := by
    refine ⟨(F i _).property.1, ?_⟩
    change signedSide (p i) (q i) (s.val i) (F i (extremeLevel (hr i) (s.val i), u)).val = r i
    cases hsi : s.val i <;> simp [signedSide, hsi, hlevel, extremeLevel]
  have hball : (F i (extremeLevel (hr i) (s.val i), bandMiddle)).val ∈ ball (0 : ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (F i _).property.1)
    intro he
    exact ((hR i _ bandMiddle).mp (mem_sphere_zero_iff_norm.mpr he)).elim
      bandMiddle_ne_endpoints.1 bandMiddle_ne_endpoints.2
  obtain ⟨s', hs', _⟩ := exists_unique_chamber_at_bandEnd p q r hr hd i (hpq i) (s.val i)
    hball (hEnd bandMiddle).2
  have hmid : (F i (extremeLevel (hr i) (s.val i), bandMiddle)).val ∈
      closure (strictChamber p q r s') ∩ closedBand (p i) (q i) (r i) := by
    rw [hs'.2.2]
    exact hEnd bandMiddle
  have hz' := frontier_subset_closure hz
  rw [closure_closure] at hz'
  have hs : s' = s.val := by
    by_contra he
    exact Set.disjoint_left.mp (strictChamber_closure_disjoint p q r hr he) hmid.1 hz'
  have hwhole : (F i (extremeLevel (hr i) (s.val i), u)).val ∈
      closure (strictChamber p q r s') ∩ closedBand (p i) (q i) (r i) := by
    rw [hs'.2.2]
    exact hEnd u
  rw [closure_strictChamber_eq_weak p q r s.val s.property, frontier_weakChamber p q r s.val hpq]
  have hcl := hwhole.1
  rw [hs, closure_strictChamber_eq_weak p q r s.val s.property] at hcl
  exact ⟨hcl, Or.inr (mem_iUnion.mpr ⟨i, (hEnd u).2⟩)⟩

/-- Follow the original rim tail and its own transverse half-side to
the marked middle corner. The original flag is read on that sector. -/
theorem forestFlag_on_retracted_sector
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (hpq : ∀ i, p i ≠ q i)
    {i : ι} {bit : Bool} {L : LevelInterval (r i) ≃ₜ QuarterWindow}
    (S : ForestSlot N i bit L) (side : Bool) (flag : RimEnd M removed)
    (tail : unitInterval → RoundDisk) (hc : Continuous tail)
    (hrim : ∀ t, (tail t).val ∈ sphere (0 : ℂ) 1)
    (hfront : ∀ t, (tail t).val ∈ frontier (closure (strictChamber p q r (S.sector side).1.val)))
    (hstart : tail 0 = outerBandPoint F i bit (L.symm (tailCorner side)))
    (hend : (tail 1).val = roundSlot R E hE flag.1 (StdSimplex.single flag.2)) :
    ∃ u, sectorTreeCutRim R E A hlevel (S.sector side) u = endPoint R flag ∧
      ∀ w ∈ uIcc (S.angle side) u,
        (∃ t, A.attach.baseArc (S.sector side) w = leftPoint _ _ (tail t)) ∨
          ∃ d, A.attach.baseArc (S.sector side) w =
            rightPoint _ _ ⟨i, bit, L.symm (tailCorner side), d⟩ := by
  let j := S.sector side
  let l := L.symm (tailCorner side)
  let f (t : unitInterval) : BandAttachment F := leftPoint _ _ (tail t)
  let w (d : unitInterval) : BandAttachment F := rightPoint _ _ ⟨i, bit, l, d⟩
  let P := range f ∪ range w
  have hm := S.corner side
  change radialSide N j (S.angle side) 1 = familyBasePoint N.attach (bandMiddleSource F i bit l) at hm
  have hmiddle : A.attach.baseArc j (S.angle side) = bandMiddleSource F i bit l :=
    ((normalizedSector_band_contact N j (bandMiddleSource F i bit l) 1 (S.angle side)).mp hm.symm).2.symm
  have hz : (F i (l, bandMiddle)).val ∈ frontier (closure (strictChamber p q r j.1.val)) := by
    have h := A.projection j (S.angle side)
    rw [hmiddle, attachedBand_middle_image] at h
    exact (OnePoint.coe_eq_coe.mp h).symm ▸
      ((orders j.1).chart (PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval.circlePoint
        (A.angleChart j (S.angle side)).val)).property
  have hfc : Continuous f := continuous_quot_mk.comp (continuous_inl.comp hc)
  have hwc : Continuous w := continuous_quot_mk.comp (continuous_inr.comp
    ((continuous_sigmaMk (σ := fun i => Bool × (LevelInterval (r i) × unitInterval)) (i := i)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
  have hmeet : f 0 = w 0 := by
    change (leftPoint _ _ (tail 0) : BandAttachment F) =
      rightPoint _ _ (⟨i, bit, l, 0⟩ : BandPatches r)
    rw [hstart]
    exact Quot.sound (r := PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment.attachRelation
      (bandPatchPoint F ∘ outerSide) (outerSide (w := r))) ⟨⟨i, bit, l⟩, rfl, rfl⟩
  have hP : IsPreconnected P := IsPreconnected.union' ⟨f 0, mem_range_self 0, ⟨0, hmeet.symm⟩⟩
    (isPreconnected_range hfc) (isPreconnected_range hwc)
  have hsub : P ⊆ attachedBandMap F hR ⁻¹'
      (includeComplex '' frontier (closure (strictChamber p q r j.1.val))) := by
    rintro _ (⟨t, rfl⟩ | ⟨d, rfl⟩)
    · exact ⟨(tail t).val, hfront t, (roundSphereBack_eq_front_on_rim (tail t) (hrim t)).symm⟩
    · exact ⟨(F i (l, bandDepth bit d)).val,
        transverse_at_middle_on_frontier hr hR hlevel hd hpq j.1 i l hz _, rfl⟩
  have hmark : A.attach.baseArc j (S.angle side) ∈ P := Or.inr ⟨1, hmiddle.symm⟩
  have hcover := preconnected_trace_in_attached_sector A hlevel hd hpq j (S.angle side) hP hsub hmark
  have htail : f 1 ∈ P := Or.inl (mem_range_self 1)
  obtain ⟨u, hu⟩ := hcover htail
  have hread : sectorTreeCutRim R E A hlevel j u = endPoint R flag := by
    apply (sectorTreeCutRim_slot_iff hE A hlevel j u flag.1 (StdSimplex.single flag.2)).mpr
    change A.attach.baseArc j u = leftPoint _ _ (tail 1) at hu
    rw [hu, bandRetraction_left]
    exact hend
  refine ⟨u, hread, ?_⟩
  let Q := (A.attach.baseArc j) ⁻¹' P
  letI bandT2 : T2Space (BandAttachment F) := A.bandChart.isEmbedding.t2Space
  have hEmb := ((A.attach.base_continuous j).isClosedEmbedding (A.attach.base_injective j)).isEmbedding
  have hpre : IsPreconnected Q := hEmb.isInducing.isPreconnected_image.mp
    ((image_preimage_eq_of_subset hcover).symm ▸ hP)
  have huQ : u ∈ Q := by
    change A.attach.baseArc j u ∈ P
    rw [hu]
    exact htail
  have hmQ : S.angle side ∈ Q := hmark
  intro v hv
  have hvQ : v ∈ Q := by
    rcases le_total (S.angle side) u with h | h
    · rw [uIcc_of_le h] at hv
      exact hpre.ordConnected.out hmQ huQ hv
    · rw [uIcc_comm, uIcc_of_le h] at hv
      exact hpre.ordConnected.out huQ hmQ hv
  rcases (show A.attach.baseArc j v ∈ P from hvQ) with ⟨t, ht⟩ | ⟨d, hd⟩
  · exact Or.inl ⟨t, ht.symm⟩
  · exact Or.inr ⟨d, hd.symm⟩

end Bolza.G4AnnulusForestFlagPlacement
