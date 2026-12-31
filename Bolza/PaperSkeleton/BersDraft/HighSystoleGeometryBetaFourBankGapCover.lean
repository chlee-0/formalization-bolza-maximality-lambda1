/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankTailCoordinates

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankGapCover

open Set Model Geodesics
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalMarkedCircle
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankTargetOverlap

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

theorem labelled_chamber_nonempty (B : FourBankChambers T removed)
    (i : Fin (boundaryCount D.incident k)) :
    let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
    (strictChamber (m ∘ B.left) (m ∘ B.right) (fun j => (B.window j).width) (B.chamber i)).Nonempty := by
  intro m
  by_contra h
  have hc : chamberClosure B (B.chamber i) = ∅ := by
    change closure (strictChamber (m ∘ B.left) (m ∘ B.right)
      (fun j => (B.window j).width) (B.chamber i)) = ∅
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty]
  obtain ⟨x, hx⟩ := (B.capProperties i).2.2.1
  have hm := (B.capProperties i).2.2.2.1 (interior_subset hx)
  exact (notMem_empty x) (hc ▸ interior_subset hm)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankGapCover
