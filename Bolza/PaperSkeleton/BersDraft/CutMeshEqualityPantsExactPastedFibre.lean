/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorClassReadout
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedWindowFibre
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestSlotSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactPastedFibre

open Set Metric Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsForest CutMeshEqualityPantsZip CutMeshEqualityPantsChamberTargets
open CutMeshEqualityPantsForestSlotSewing CutMeshEqualityPantsMarkedWindowFibre
open CutMeshEqualityPantsRadialClass CutMeshEqualityPantsSectorClassReadout
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

abbrev ForestBandIndex (M : SurfaceMesh v e f b) (removed : Finset (Fin e)) :=
  {i : Fin e // i ∈ forestEdges M removed}

variable {p q : ForestBandIndex M removed → ℂ} {r : ForestBandIndex M removed → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- The actual chartwise equality of the pasted map is exactly
equality in the original tree-cut forest quotient. -/
theorem exact_pasted_fibre
    (R : CellRealization K M) (J : TreeCut R removed ≃ₜ N.Source) (marks : MarkedForestArcs R J)
    (hpair : ∀ i, marks.slot i false ≠ marks.slot i true ∧
      slotLabel (marks.slot i false) = i.val ∧ slotLabel (marks.slot i true) = i.val)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i)
    (cap : (ForestBandIndex M removed → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hcompression : ∀ s, capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (hg : ∀ j, Continuous (g j))
    (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (x y : TreeCut R removed) :
    P (J x) = P (J y) ↔ Quot.mk (forestIdentification R removed) x = Quot.mk (forestIdentification R removed) y := by
  have hmark (i : ForestBandIndex M removed) (bit : Bool) (z : QuarterWindow) :
      J (cutSide R removed (marks.slot i bit).val (edgeInterval.symm (windowParameter z))) =
        CutMeshPlanarNormalSourceDiskForestWindow.markedForestWindow N i bit (marks.levels i) z :=
    (marks.trace i bit _).trans ((marks.arc i bit).middle z)
  have base (u w : TreeCut R removed) (z : BandAttachment F)
      (hz : familyBasePoint N.attach z = J u) (he : P (J u) = P (J w)) :
      Quot.mk (forestIdentification R removed) u = Quot.mk (forestIdentification R removed) w := by
    have h := forest_class_of_base_collision N R hd hpq cap U hg P hbase hpatch J
      marks.slot marks.forest marks.sameLabel marks.levels hmark z w (by rw [hz]; exact he)
    rw [hz, J.symm_apply_apply] at h
    exact h
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Quot.exists_rep (J x)
    rcases z with z | ⟨j, z⟩
    · exact base x y z hz h
    · change familyPatchPoint N.attach j z = J x at hz
      obtain ⟨w, hw⟩ := Quot.exists_rep (J y)
      rcases w with w | ⟨k, w⟩
      · exact (base y x w hw h.symm).symm
      · change familyPatchPoint N.attach k w = J y at hw
        have he := forest_class_of_sector_collision R J marks hlevel hd hpq cap U hcompression P hpatch hg
          j k z w (by rw [hz, hw]; exact h)
        simp only [normalizedForestClass, hz, hw, J.symm_apply_apply] at he
        exact he
  · intro h
    exact pasted_map_eq_of_forest_class R N cap U hcompression P hbase hpatch J
      (fun i => marks.slot i false) (fun i => marks.slot i true) hpair id marks.levels marks.arc
      (fun i => marks.trace i false) (fun i => marks.trace i true) h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactPastedFibre
