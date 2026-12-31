/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusTreeCutEndpointEquivalence
public import Bolza.G4AnnulusOriginalFlagUniqueness
public import Bolza.G4AnnulusCappedSectorOriginalGap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusEndpointOfPlacedFlags

open Set Metric Topology Convexity
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalRim
open G4AnnulusBandRimRetraction G4AnnulusCappedSectorOriginalGap G4AnnulusNormalizedRadialSide
open G4AnnulusOriginalFlagUniqueness G4AnnulusSectorOriginalGap G4AnnulusSectorTreeCutRim
open G4AnnulusSectorTurn G4AnnulusSlotEndpointContact G4AnnulusTreeCutEndpointEquivalence

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem same_sector_contact_of_flags (N : NormalizedChamberDisk A g hm)
    (D : DualTree M Finset.univ removed)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (label : Fin b ↪ ChamberIndex p q r)
    (a d : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → unitInterval) (had : ∀ c i, a c i < d c i)
    (hcap : ∀ j, capped j = true ↔ j ∈ range label)
    (hg : ∀ c j, j.1 = label c →
      g j = cuffAngle (a c) (d c) (had c) ∘ sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j)
    (hforest : ∀ s : RetainedSlot M removed, slotLabel s ∈ forestEdges M removed →
      ∃ (i : ι) (bit : Bool) (l : LevelInterval (r i)), l ∈ bandLevelInterior (r i) ∧
        (outerBandPoint F i bit l).val = roundSlot R E hE s midpoint)
    (hcuff : ∀ j t (s : RetainedSlot M removed), slotLabel s ∉ forestEdges M removed →
      (bandRetraction F (A.attach.baseArc j t)).val = roundSlot R E hE s midpoint →
      ∃ c, j.1 = label c ∧
        ∃ i, (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j) t ∈ Ioo (a c i) (d c i))
    (j : ChamberSector orders) {u w : unitInterval} (huw : u ≤ w)
    (x y : RimEnd M removed)
    (hx : sectorTreeCutRim R E A hlevel j u = endPoint R x)
    (hy : sectorTreeCutRim R E A hlevel j w = endPoint R y)
    (he : radialSide N j u 0 = radialSide N j w 0) : endPoint R x = endPoint R y := by
  by_cases hj : capped j.1 = true
  · obtain ⟨c, hc⟩ := (hcap j.1).mp hj
    refine cappedSector_contact_original_endPoint_eq N D hE hlevel hd j hj
      (a c) (d c) (had c) (hg c j hc.symm) hforest ?_ huw he x y hx hy
    intro s hs t ht
    obtain ⟨c', hc', i, hi⟩ := hcuff j t s hs ht
    have hcc := label.injective (hc'.symm.trans hc.symm)
    subst c'
    exact ⟨i, hi⟩
  · refine sectorGap_original_endPoint_eq D hE A hlevel hd j huw hforest ?_ x y hx hy
    intro s hs t _ ht
    obtain ⟨c, hc, _⟩ := hcuff j t s hs ht
    exact hj ((hcap j.1).mpr ⟨c, hc.symm⟩)

/-- Read the exact original tree-cut endpoint equivalence from the
placed flags and their local midpoint data. Both implications hold
for any mixture of original cuff and forest flags. -/
theorem treeCutEndpointEquivalence_of_placed_flags (N : NormalizedChamberDisk A g hm)
    (D : DualTree M Finset.univ removed)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i k => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p k) (q k) (r k)))
    (left right : ι → RetainedSlot M removed) (width : ι → ℝ)
    (B : ∀ i, BandWindowMatch R E hE (left i) (right i) (width i))
    (hp : ∀ i, p i = roundPoint (circleMidpoint R E hE (left i)))
    (hq : ∀ i, q i = roundPoint (circleMidpoint R E hE (right i)))
    (hw : ∀ i, r i = (B i).width)
    (label : Fin b ↪ ChamberIndex p q r)
    (a d : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → unitInterval) (had : ∀ c i, a c i < d c i)
    (hcap : ∀ j, capped j = true ↔ j ∈ range label)
    (hg : ∀ c j, j.1 = label c →
      g j = cuffAngle (a c) (d c) (had c) ∘ sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j)
    (hforest : ∀ s : RetainedSlot M removed, slotLabel s ∈ forestEdges M removed →
      ∃ (i : ι) (bit : Bool) (l : LevelInterval (r i)), l ∈ bandLevelInterior (r i) ∧
        (outerBandPoint F i bit l).val = roundSlot R E hE s midpoint)
    (hcuff : ∀ j t (s : RetainedSlot M removed), slotLabel s ∉ forestEdges M removed →
      (bandRetraction F (A.attach.baseArc j t)).val = roundSlot R E hE s midpoint →
      ∃ c, j.1 = label c ∧
        ∃ i, (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j) t ∈ Ioo (a c i) (d c i))
    (arc : RetainedSlot M removed → unitInterval → N.Source)
    (hplaced : ∀ x : RimEnd M removed, ∃ (j : ChamberSector orders) (u : unitInterval),
      sectorTreeCutRim R E A hlevel j u = endPoint R x ∧
        arc x.1 (edgeInterval (StdSimplex.single x.2)) = radialSide N j u 0) :
    TreeCutEndpointEquivalence R arc := by
  intro s t x y
  obtain ⟨j, u, hj, hju⟩ := hplaced (s, x)
  obtain ⟨k, w, hk, hkw⟩ := hplaced (t, y)
  change endPoint R (s, x) = endPoint R (t, y) ↔ _
  change arc s (edgeInterval (StdSimplex.single x)) = radialSide N j u 0 at hju
  change arc t (edgeInterval (StdSimplex.single y)) = radialSide N k w 0 at hkw
  rw [hju, hkw]
  constructor
  · intro he
    obtain ⟨rfl, rfl⟩ := equal_original_flags_same_sector_parameter hE A hlevel left right width B
      hp hq hw hj hk he
    rfl
  · intro he
    have h := (innerSlot_contact_iff N j k u w).mp he
    obtain rfl := h.1
    rcases le_total u w with huw | hwu
    · exact same_sector_contact_of_flags N D hE hlevel hd label a d had hcap hg hforest hcuff
        j huw (s, x) (t, y) hj hk he
    · exact (same_sector_contact_of_flags N D hE hlevel hd label a d had hcap hg hforest hcuff
        j hwu (t, y) (s, x) hk hj he.symm).symm

end Bolza.G4AnnulusEndpointOfPlacedFlags
