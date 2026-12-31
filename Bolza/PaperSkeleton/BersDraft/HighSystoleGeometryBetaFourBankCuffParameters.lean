/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
import Bolza.G4AnnulusChamberCuffAngles
import Bolza.G4AnnulusCuffCompressionFamily
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffParameters

open Set Metric Model Geodesics
open CutMeshDualTree TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusChamberCuffAngles G4AnnulusCuffCompressionFamily G4AnnulusSectorTurn
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- Keep the continuous original cuff parameters needed for the midpoint
and endpoint readout on the same disk as the normalized cuff arcs. -/
theorem exists_four_bank_cuff_rim_with_parameters (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) {F : FourBankRectangles B}
    {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
    {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
    (A : ChamberSourceDisk hR orders capped)
    (hcap : ∀ i, capped (fourBankChamberLabel B i) = true) :
    ∃ (g : ChamberSector orders → unitInterval → unitInterval) (_ : ∀ j, Continuous (g j))
      (hm : ∀ j, Monotone (g j)) (N : NormalizedChamberDisk A g hm)
      (mark : ∀ i, FourBankCuffRim N i), ∀ i l, Continuous ((mark i).param l) := by
  classical
  let label := fourBankChamberLabel B
  have hex (i : Fin (boundaryCount D.incident k)) :=
    exists_cuff_angles_on_chamber_chart T.cells tree B.disk B.rim A (label i) i
      (four_bank_cuff_frontier B i)
  choose slot sector u a d had _ hslot using hex
  let cuff (i : Fin (boundaryCount D.incident k)) := cuffAngle (a i) (d i) (had i)
  let θ (j : ChamberSector orders) := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
  let compress := chamberCompression label cuff
  let g (j : ChamberSector orders) := compress j.1 ∘ θ j
  have hc (s : FourBankChamberIndex B) : Continuous (compress s) ∧ Monotone (compress s) :=
    chamberCompression_continuous_monotone label cuff
      (fun i => ⟨cuffAngle_continuous (a i) (d i) (had i), cuffAngle_monotone (a i) (d i) (had i)⟩) s
  have hg (j : ChamberSector orders) : Continuous (g j) :=
    (hc j.1).1.comp ((sectorTurn_continuous (orders j.1).marks j.2).comp (A.angleChart j).continuous)
  have hm (j : ChamberSector orders) : Monotone (g j) :=
    (hc j.1).2.comp (sectorTurn_affineChart_strictMono (orders j.1).marks j.2
      (A.angleChart j) (A.angleChart_val j)).monotone
  obtain ⟨N⟩ := exists_normalizedChamberDisk A g hg hm
  have hr (i : Fin (boundaryCount D.incident k)) (l : Fin ((orders (label i)).marks.length + 1)) :
      g ⟨label i, l⟩ = cuff i ∘ θ ⟨label i, l⟩ := by
    change chamberCompression label cuff (label i) ∘ θ ⟨label i, l⟩ = _
    rw [chamberCompression_label]
  let mark (i : Fin (boundaryCount D.incident k)) : FourBankCuffRim N i := by
    refine ⟨slot i, sector i, u i, a i, d i, had i, hr i, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun l => (hslot i l).1
    · exact fun l => (hslot i l).2.2.2.1
    · exact fun l => (hslot i l).2.2.2.2
    · intro l
      have hi : Function.Injective (g ⟨label i, sector i l⟩ ∘ u i l) := by
        rw [hr i]
        exact (hslot i l).2.2.1
      exact (N.cuffSlot_arc ⟨label i, sector i l⟩ (hcap i) (hg _) (u i l) (hslot i l).2.1 hi).1
    · intro l
      have hi : Function.Injective (g ⟨label i, sector i l⟩ ∘ u i l) := by
        rw [hr i]
        exact (hslot i l).2.2.1
      exact (N.cuffSlot_arc ⟨label i, sector i l⟩ (hcap i) (hg _) (u i l) (hslot i l).2.1 hi).2
  exact ⟨g, hg, hm, N, mark, fun i l => (hslot i l).2.1⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffParameters
