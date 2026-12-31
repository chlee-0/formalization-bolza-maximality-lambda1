/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedBankAngles
public import Bolza.TorusTwoHoledCutIndexedCollars

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomDoubleCutBankHalf

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open TorusTwoHoledCutIndexedCollars TorusTwoHoledCutMarkedClipping TorusTwoHoledCutCompatibleCore
open TorusTwoHoledCutClippedRefinement TorusTwoHoledCutBankSegment
open TorusTwoHoledGeomMinimum
open TorusTwoHoledGeomClippedFaceSelection TorusTwoHoledGeomClippedFanCompletion
open TorusTwoHoledGeomClippedSewingFromBanks TorusTwoHoledGeomClippedBankAngles

/-- The local inward weak half-plane theorem for the selected
two-cuff collars. This is the two-cuff case of the side-handle
local-cuff input used by the numbered bank count. -/
def TwoCuffNativeBankHalves : Prop :=
  ∀ (X : GenusTwo) (c : Fin 2 → SimpleGeodesic X.val)
    (hd : Pairwise fun i j => Disjoint (range (c i).path) (range (c j).path)),
    NativeBankHalf (exists_collars c hd).some

theorem twoCuffBanksAndAngles_of_upstream (hHalf : TwoCuffNativeBankHalves) :
    TwoCuffBanksAndAngles := by
  intro X c hd
  let A := (exists_collars c hd).some
  obtain ⟨C⟩ := exists_compatible_core A
  obtain ⟨M⟩ := exists_marked_clipping (Nat.le_succ 2) c UpperHalfPlane.I
  obtain ⟨d, ⟨S⟩⟩ := exists_clipped_face_selection C M
  refine ⟨UpperHalfPlane.I, C, M, d, S, fun k => ?_⟩
  letI finiteLeaves : Finite (RefinedFace M d) := refinedFace_finite M d
  let E := (Finite.equivFin (SideLeaf S k)).symm
  obtain ⟨B, hAngle⟩ := exists_clipped_banks_and_angles_of_upstream S E (hHalf X c hd)
  exact ⟨_, E, B, hAngle⟩

theorem doubleCutConnected_of_upstream (hHalf : TwoCuffNativeBankHalves) : DoubleCutConnected :=
  doubleCutConnected_of_clipped_sewing
    (twoCuffClippedSewing_of_banks_and_angles (twoCuffBanksAndAngles_of_upstream hHalf))

end Bolza.TorusTwoHoledGeomDoubleCutBankHalf
