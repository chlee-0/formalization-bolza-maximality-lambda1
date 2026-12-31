/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRadialSewing
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestClassSound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestSlotSewing

open Set Metric Topology CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest CutMeshEqualityPantsZip
open CutMeshEqualityPantsForestClassSound CutMeshPlanarNormalBridgeRim
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsRadialSewing
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandAttachment
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalSourceDiskForestWindow CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The pasted map respects a complete original forest-slot pairing,
including both window joins and both mesh endpoints. -/
theorem pasted_map_sews_forest_slot (N : NormalizedChamberDisk A g hm)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hcompression : ∀ s, capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (i : ι) (L : LevelInterval (r i) ≃ₜ QuarterWindow)
    (W : ∀ b : Bool, ForestSlot N i b L) (b : Bool) (t : unitInterval) :
    P ((W b).arc t) = P ((W (!b)).arc t) := by
  have hwindow (z : QuarterWindow) :
      P (markedForestWindow N i b L z) = P (markedForestWindow N i (!b) L z) := by
    simp only [markedForestWindow, hbase, attachedBand_middle_image]
  rcases forestSlot_parameter_cases t with ⟨z, rfl⟩ | ⟨side, z, rfl, _⟩
  · rw [(W b).middle z, (W (!b)).middle z]
    exact hwindow z
  · rw [(W b).tail side z, (W (!b)).tail side z]
    apply radial_target_eq_of_outer_eq N cap U hcompression P hpatch
    rw [(W b).corner side, (W (!b)).corner side]
    exact hwindow (tailCorner side)

/-- The direction from the original quotient to the target map uses the
same old edge parameter on the two marked forest arcs. -/
theorem pasted_map_eq_of_forest_class
    {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
    {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
    (R : CellRealization K M) (N : NormalizedChamberDisk A g hm)
    (cap : (ι → Bool) → Set ℂ) (U : ∀ s, ChamberTarget A g hm cap s)
    (hcompression : ∀ s, capped s = true →
      ∃ (n : ℕ) (a d : Fin (n + 1) → unitInterval) (had : ∀ i, a i < d i),
        ∀ j, g ⟨s, j⟩ = cappedSectorAngle a d had (orders s).marks j (A.angleChart ⟨s, j⟩))
    (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((U j.1).map j.2 x))
    (J : TreeCut R removed ≃ₜ N.Source)
    (left right : {i : Fin e // i ∈ forestEdges M removed} → RetainedSlot M removed)
    (hpair : ∀ i, left i ≠ right i ∧ slotLabel (left i) = i.val ∧ slotLabel (right i) = i.val)
    (band : {i : Fin e // i ∈ forestEdges M removed} → ι)
    (L : ∀ i, LevelInterval (r (band i)) ≃ₜ QuarterWindow)
    (W : ∀ i b, ForestSlot N (band i) b (L i))
    (hleft : ∀ i (t : unitInterval),
      J (cutSide R removed (left i).val (edgeInterval.symm t)) = (W i false).arc t)
    (hright : ∀ i (t : unitInterval),
      J (cutSide R removed (right i).val (edgeInterval.symm t)) = (W i true).arc t)
    {x y : TreeCut R removed}
    (he : Quot.mk (forestIdentification R removed) x = Quot.mk (forestIdentification R removed) y) :
    P (J x) = P (J y) := by
  apply forest_class_eq_implies_map_eq R left right hpair (P ∘ J) ?_ he
  intro i t
  change P (J (cutSide R removed (left i).val (edgeInterval.symm t))) =
    P (J (cutSide R removed (right i).val (edgeInterval.symm t)))
  rw [hleft, hright]
  exact pasted_map_sews_forest_slot N cap U hcompression P hbase hpatch (band i) (L i) (W i) false t

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestSlotSewing
