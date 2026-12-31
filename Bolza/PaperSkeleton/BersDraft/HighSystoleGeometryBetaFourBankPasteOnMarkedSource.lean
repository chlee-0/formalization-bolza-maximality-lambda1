/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTargets
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorPaste
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargetRange

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasteOnMarkedSource

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalChamberCappedRange
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSphereCapInversion
open CutMeshEqualityPantsChamberTargetRange CutMeshEqualityPantsChamberTargets
open CutMeshEqualityPantsLabelledTargetCaps CutMeshEqualityPantsSectorPaste CutMeshEqualityPantsSectorTarget
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankCapTargets HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankTargetOverlap (chamberClosure)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Paste the chosen cap targets on the very disk carrying the marked rim. -/
theorem exists_four_bank_paste_on_marked_source (N : NormalizedChamberDisk A g hm)
    (hcapped : ∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i) :
    ∃ (Q : ∀ s, ChamberTarget A g hm (labelledTargetCap B.chamber B.cap) s)
      (P : N.Source → OnePoint ℂ), Continuous P ∧
      (∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x) ∧
      (∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x)) ∧
      range P = (⋃ i, includeComplex '' interior (B.cap i))ᶜ := by
  let K := labelledTargetCap B.chamber B.cap
  let Q (s : FourBankChamberIndex B) : ChamberTarget A g hm K s :=
    Classical.choice (exists_four_bank_cap_target N hcapped (fun i => ⟨mark i⟩) s)
  obtain ⟨P, hP, hband, hsector, hrange⟩ := exists_normalizedSectorPaste N
    (fun j => (Q j.1).map j.2) (fun j => (Q j.1).continuous_map j.2)
    (fun j u => (Q j.1).outer j.2 u)
  let base := range (attachedBandMap F hR)
  have hUnion :
      (⋃ j : ChamberSector orders, includeComplex '' range ((Q j.1).map j.2)) =
        ⋃ s : ForestLabel T removed → Bool, includeComplex '' (chamberClosure B s \ interior (K s)) :=
    chamberTarget_range_union (A := A) (g := g) (hm := hm) K Q
  have hCut :
      base ∪ (⋃ s : ForestLabel T removed → Bool,
        includeComplex '' (chamberClosure B s \ interior (K s))) =
        (⋃ s : ForestLabel T removed → Bool, includeComplex '' interior (K s))ᶜ :=
    attachedBand_union_chambers_capped_range F hR
      (fun i => (B.window i).positive) (four_bank_band_midpoints_ne B) K
      (four_bank_labelled_cap_subset B)
  have hCaps := congrArg (fun V : Set (OnePoint ℂ) => Vᶜ) (labelledTargetCap_open_union B.chamber B.cap)
  exact ⟨Q, P, hP, hband, hsector,
    hrange.trans ((congrArg (fun V : Set (OnePoint ℂ) => base ∪ V) hUnion).trans (hCut.trans hCaps))⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasteOnMarkedSource
