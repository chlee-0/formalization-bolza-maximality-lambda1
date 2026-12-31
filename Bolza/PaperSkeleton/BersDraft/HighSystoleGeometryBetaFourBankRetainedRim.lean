/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
import Bolza.G4AnnulusCuffMidpointReadout
public import Bolza.G4AnnulusForestSlotSeparation
import Bolza.CutMeshPlanarNormalCuffIndex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRetainedRim

open Set Metric Model Geodesics
open ThinPartFermi (Plane)
open CutMeshDualTree CutMeshEqualityPantsForest CutMeshIncidenceCounts
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffIndex CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffMidpointReadout G4AnnulusForestSlotCoordinates G4AnnulusForestSlotSeparation
open G4AnnulusNormalizedRadialSide
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

abbrev cuffSector (mark : ∀ i, FourBankCuffRim N i) (i : BoundaryIndex T.mesh) :
    ChamberSector orders :=
  ⟨fourBankChamberLabel B i.1, (mark i.1).sector i.2⟩

abbrev cuffRimSlot (mark : ∀ i, FourBankCuffRim N i) (i : BoundaryIndex T.mesh) :
    RetainedSlot T.mesh removed := (mark i.1).slot i.2

abbrev forestRimBit (d : ForestLabel T removed → Bool) (p : WindowSide T removed) : Bool :=
  if p.2 then !(d p.1) else d p.1

theorem cuffRimSlot_boundary (mark : ∀ i, FourBankCuffRim N i) (i : BoundaryIndex T.mesh) :
    slotLabel (cuffRimSlot mark i) ∈ T.mesh.boundaryEdges :=
  ((mark i.1).slot_label i.2).symm ▸ cuffIndexEdge_mem T.mesh i

private theorem bank_ne_cuff (mark : ∀ i, FourBankCuffRim N i) (p : WindowSide T removed)
    (i : BoundaryIndex T.mesh) : bankSlot B p ≠ cuffRimSlot mark i := by
  intro e
  have he := congrArg slotLabel e
  rw [bankSlot_label] at he
  exact (mem_forestEdges.mp p.1.property).2 (he.symm ▸ cuffRimSlot_boundary mark i)

theorem four_bank_retained_slot_index_bijective (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) :
    Function.Bijective (Sum.elim (bankSlot B) (cuffRimSlot mark)) := by
  constructor
  · rintro (p | i) (q | j) h
    · exact congrArg Sum.inl (bankSlot_injective B h)
    · exact (bank_ne_cuff mark p j h).elim
    · exact (bank_ne_cuff mark q i h.symm).elim
    · have he : cuffRimSlot mark i = cuffRimSlot mark j := h
      exact congrArg Sum.inr (cuffIndexEdge_injective T.mesh
        (((mark i.1).slot_label i.2).symm.trans
          ((congrArg slotLabel he).trans ((mark j.1).slot_label j.2))))
  · intro s
    by_cases hs : slotLabel s ∈ forestEdges T.mesh removed
    · obtain ⟨p, hp⟩ := bankSlot_of_forest_label B s hs
      exact ⟨Sum.inl p, hp⟩
    · obtain ⟨i, l, hi⟩ := retained_nonforest_slot_in_cuff_family tree (fun i => (mark i).slot)
        (fun i => (mark i).slot_label) s hs
      exact ⟨Sum.inr ⟨i, l⟩, hi⟩

/-- The forest copies and cuff cycles enumerate the actual retained slots. -/
def fourBankRetainedSlotEquiv (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) :
    WindowSide T removed ⊕ BoundaryIndex T.mesh ≃ RetainedSlot T.mesh removed :=
  Equiv.ofBijective _ (four_bank_retained_slot_index_bijective tree mark)

abbrev indexedRimArc (mark : ∀ i, FourBankCuffRim N i) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels) :
    WindowSide T removed ⊕ BoundaryIndex T.mesh → unitInterval → N.Source :=
  Sum.elim (fun p => (W p.1 (forestRimBit d p)).arc ∘ bankLevel B p)
    (fun i t => radialSide N (cuffSector mark i) ((mark i.1).param i.2 t) 0)

/-- The normalized disk reads every retained slot in its original parameter. -/
def fourBankRetainedArc (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (s : RetainedSlot T.mesh removed) : unitInterval → N.Source :=
  indexedRimArc mark d W ((fourBankRetainedSlotEquiv tree mark).symm s)

theorem four_bank_retained_arc_forest (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels) (p : WindowSide T removed) (t : unitInterval) :
    fourBankRetainedArc tree mark d W (bankSlot B p) t =
      (W p.1 (forestRimBit d p)).arc (bankLevel B p t) := by
  have he : fourBankRetainedSlotEquiv tree mark (Sum.inl p) = bankSlot B p :=
    Equiv.ofBijective_apply _ _ _
  change indexedRimArc mark d W ((fourBankRetainedSlotEquiv tree mark).symm (bankSlot B p)) t = _
  rw [← he, Equiv.symm_apply_apply] <;> rfl

theorem four_bank_retained_arc_cuff (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels) (i : BoundaryIndex T.mesh) (t : unitInterval) :
    fourBankRetainedArc tree mark d W (cuffRimSlot mark i) t =
      radialSide N (cuffSector mark i) ((mark i.1).param i.2 t) 0 := by
  have he : fourBankRetainedSlotEquiv tree mark (Sum.inr i) = cuffRimSlot mark i :=
    Equiv.ofBijective_apply _ _ _
  change indexedRimArc mark d W ((fourBankRetainedSlotEquiv tree mark).symm (cuffRimSlot mark i)) t = _
  rw [← he, Equiv.symm_apply_apply] <;> rfl

theorem four_bank_retained_arc_properties (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels) (s : RetainedSlot T.mesh removed) :
    Continuous (fourBankRetainedArc tree mark d W s) ∧
      Function.Injective (fourBankRetainedArc tree mark d W s) ∧
      ∀ t, (N.disk (fourBankRetainedArc tree mark d W s t)).val ∈ sphere (0 : Plane) 1 := by
  unfold fourBankRetainedArc
  cases (fourBankRetainedSlotEquiv tree mark).symm s with
  | inl p =>
    let U := W p.1 (forestRimBit d p)
    exact ⟨U.continuous.comp (bankLevel B p).continuous,
      (forestSlot_injective U).comp (bankLevel B p).injective, fun t => U.rim _⟩
  | inr i =>
    exact ⟨((mark i.1).closed_arc i.2).continuous, ((mark i.1).closed_arc i.2).injective,
      (mark i.1).on_rim i.2⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRetainedRim
