/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsWindowTailReadout
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPositiveSectorContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
public import Bolza.CutMeshPlanarNormalBridgeRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialClass

open Set Metric Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsForest CutMeshEqualityPantsZip CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsPositiveSectorContact
open CutMeshEqualityPantsWindowTailReadout
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

abbrev normalizedForestClass (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source)
    (z : N.Source) : ForestZip R removed :=
  Quot.mk (forestIdentification R removed) (J.symm z)

/-- The two marked source arcs for every band, with their original
edge labels and parameters. The two arcs use one shared window chart. -/
structure MarkedForestArcs (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source) where
  slot : ι → Bool → RetainedSlot M removed
  forest : ∀ i bit, slotLabel (slot i bit) ∈ forestEdges M removed
  sameLabel : ∀ i bit, slotLabel (slot i bit) = slotLabel (slot i (!bit))
  levels : ∀ i, LevelInterval (r i) ≃ₜ QuarterWindow
  arc : ∀ i bit, ForestSlot N i bit (levels i)
  trace : ∀ i bit u,
    J (cutSide R removed (slot i bit).val (edgeInterval.symm u)) = (arc i bit).arc u

/-- The radius of a point on either side of a window end gives the same
original forest class in the two sectors. This also applies at zero. -/
theorem radial_class_eq_of_frontier_angle [Finite ι]
    (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source) (marks : MarkedForestArcs R J)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (s : ChamberIndex p q r) (cap : (ι → Bool) → Set ℂ) (U : ChamberTarget A g hm cap s)
    (j k : Fin ((orders s).marks.length + 1)) (t u v : unitInterval)
    (ha : circlePoint (A.angleChart ⟨s, j⟩ u).val = circlePoint (A.angleChart ⟨s, k⟩ v).val) :
    normalizedForestClass R J (radialSide N ⟨s, j⟩ u t) =
      normalizedForestClass R J (radialSide N ⟨s, k⟩ v t) := by
  have h1 := (U.fibre j k 1 u 1 v).mpr ⟨rfl, Or.inr ⟨one_ne_zero, ha⟩⟩
  have he := (positive_sector_contact N hlevel hd hpq s cap U j k 1 u 1 v one_ne_zero).mp h1
  rcases he.2 with ⟨rfl, rfl⟩ | ⟨i, bit, hj, hk⟩
  · rfl
  · obtain ⟨w, hw, hw'⟩ := paired_radials_on_original_tails N i (marks.levels i) (marks.arc i)
      (s.val i) bit ⟨s, j⟩ ⟨s, k⟩ u v t hj hk
    rw [hw, hw', ← marks.trace i bit w, ← marks.trace i (!bit) w]
    change Quot.mk (forestIdentification R removed)
      (J.symm (J (cutSide R removed (marks.slot i bit).val (edgeInterval.symm w)))) =
      Quot.mk (forestIdentification R removed)
        (J.symm (J (cutSide R removed (marks.slot i (!bit)).val (edgeInterval.symm w))))
    simp only [J.symm_apply_apply]
    exact Quot.sound ⟨(marks.slot i bit).val, (marks.slot i (!bit)).val, edgeInterval.symm w,
      marks.forest i bit, marks.sameLabel i bit, rfl, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialClass
