/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk
public import Bolza.G4AnnulusNormalizedCuffSlots
public import Bolza.G4AnnulusNormalizedRadialSide

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim

open Set Metric Topology Model Geodesics
open CutMeshBase CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsCircleInterval
open ThinPartFermi (Plane)
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource
open G4AnnulusNormalizedCuffSlots G4AnnulusNormalizedRadialSide G4AnnulusSectorTurn
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Slot coordinates at the radius-zero side of one of the actual
cuff chambers. The angular and source data use the same sector chart. -/
structure FourBankCuffRim (N : NormalizedChamberDisk A g hm)
    (i : Fin (boundaryCount D.incident k)) where
  slot : Fin ((T.mesh.cycle i).length + 1) → RetainedSlot T.mesh removed
  sector : Fin ((T.mesh.cycle i).length + 1) → Fin ((orders (fourBankChamberLabel B i)).marks.length + 1)
  param : Fin ((T.mesh.cycle i).length + 1) → unitInterval → unitInterval
  left : Fin ((T.mesh.cycle i).length + 1) → unitInterval
  right : Fin ((T.mesh.cycle i).length + 1) → unitInterval
  lt : ∀ j, left j < right j
  compression : ∀ j,
    let s := fourBankChamberLabel B i
    g ⟨s, j⟩ = cuffAngle left right lt ∘ sectorTurn (orders s).marks j ∘ A.angleChart ⟨s, j⟩
  slot_label : ∀ l, slotLabel (slot l) = (T.mesh.cycle i).edge l
  angle_range : ∀ l,
    let s := fourBankChamberLabel B i
    range (sectorTurn (orders s).marks (sector l) ∘ A.angleChart ⟨s, sector l⟩ ∘ param l) =
      Icc (left l) (right l)
  outer_trace : ∀ l t,
    let s := fourBankChamberLabel B i
    ((orders s).chart (circlePoint (A.angleChart ⟨s, sector l⟩ (param l t)).val)).val =
      roundSlot T.cells B.disk B.rim (slot l) (edgeInterval.symm t)
  closed_arc : ∀ l, IsClosedEmbedding
    (fun t => radialSide N ⟨fourBankChamberLabel B i, sector l⟩ (param l t) 0)
  on_rim : ∀ l t,
    (N.disk (radialSide N ⟨fourBankChamberLabel B i, sector l⟩ (param l t) 0)).val ∈
      sphere (0 : Plane) 1

/-- The normalized disk carries all original cuff traces with the same
angular compression that will be used on its target cap circles. -/
theorem exists_four_bank_cuff_rim (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) {F : FourBankRectangles B}
    {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
    {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
    (A : ChamberSourceDisk hR orders capped)
    (hcap : ∀ i, capped (fourBankChamberLabel B i) = true) :
    ∃ (g : ChamberSector orders → unitInterval → unitInterval) (_ : ∀ j, Continuous (g j))
      (hm : ∀ j, Monotone (g j)) (N : NormalizedChamberDisk A g hm),
      ∀ i, Nonempty (FourBankCuffRim N i) := by
  obtain ⟨g, hg, hm, N, hslots⟩ := exists_normalized_cuff_slots T.cells tree B.disk B.rim A
    (fourBankChamberLabel B) (four_bank_cuff_frontier B) hcap
  refine ⟨g, hg, hm, N, fun i => ?_⟩
  obtain ⟨slot, sector, u, a, b, hab, hg', hs⟩ := hslots i
  exact ⟨⟨slot, sector, u, a, b, hab, hg', fun l => (hs l).1,
    fun l => (hs l).2.1, fun l => (hs l).2.2.1, fun l => (hs l).2.2.2.1,
    fun l => (hs l).2.2.2.2⟩⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
