/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankNormalizedTreeCut
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRadialWindow
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsPositiveSectorContact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPositiveForestFibre

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsCircleInterval
open CutMeshEqualityPantsForest (forestEdges)
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsPositiveSectorContact
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBandHalfPatches (extremeLevel)
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankNormalizedTreeCut HighSystoleGeometryBetaFourBankRadialWindow
open HighSystoleGeometryBetaFourBankTailCoordinates (bandScore)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

private theorem forest_class_of_radial_contact {N : NormalizedChamberDisk A g hm}
    (s : FourBankChamberIndex B) (J : TreeCut T.cells removed ≃ₜ N.Source)
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    (j l : Fin ((orders s).marks.length + 1)) (u v t : unitInterval)
    (hcontact : (j = l ∧ u = v) ∨ ∃ (i : ForestLabel T removed) (b : Bool),
      N.attach.baseArc ⟨s, j⟩ u = bandMiddleSource F i b (extremeLevel (B.window i).positive (s.val i)) ∧
      N.attach.baseArc ⟨s, l⟩ v = bandMiddleSource F i (!b) (extremeLevel (B.window i).positive (s.val i))) :
    Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u t)) =
      Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, l⟩ v t)) := by
  rcases hcontact with ⟨rfl, rfl⟩ | ⟨i, b, h₁, h₂⟩
  · rfl
  · obtain ⟨z, hz₁, hz₂⟩ := four_bank_radial_window_pair N i b (s.val i) (B.window i).levels
      (W i) ⟨s, j⟩ ⟨s, l⟩ u v t h₁ h₂
    simp only [hz₁, hz₂, ← hslot i b z, ← hslot i (!b) z, Homeomorph.symm_apply_apply]
    have hl (c : Bool) := four_bank_half_slot_label B d i c
    have hf : slotLabel (fourBankHalfSlot B d i b) ∈ forestEdges T.mesh removed := by
      rw [hl b]
      exact i.property
    exact Quot.sound ⟨(fourBankHalfSlot B d i b).val, (fourBankHalfSlot B d i (!b)).val,
      edgeInterval.symm z, hf, (hl b).trans (hl (!b)).symm, rfl, rfl⟩

/-- Rays with one original outer angle stay in one forest class at
every common radius, including at the inner ends of the marked rays. -/
theorem four_bank_forest_class_of_outer_angle {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (s : FourBankChamberIndex B) (J : TreeCut T.cells removed ≃ₜ N.Source)
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    (j l : Fin ((orders s).marks.length + 1)) (u v t : unitInterval)
    (hangle : circlePoint (A.angleChart ⟨s, j⟩ u).val = circlePoint (A.angleChart ⟨s, l⟩ v).val) :
    Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u t)) =
      Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, l⟩ v t)) :=
  forest_class_of_radial_contact s J d W hslot j l u v t
    ((outer_contact N hlevel B.bandsDisjoint (four_bank_band_midpoints_ne B) s j l u v).mp hangle)

/-- A collision of positive-radius sector points in one chamber has
one original forest class, including at the two ends of a full turn. -/
theorem four_bank_forest_class_of_positive_contact {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (s : FourBankChamberIndex B) (cap : (ForestLabel T removed → Bool) → Set ℂ)
    (Q : ChamberTarget A g hm cap s) (P : N.Source → OnePoint ℂ)
    (hP : ∀ j x, P (familyPatchPoint N.attach ⟨s, j⟩ x) = includeComplex (Q.map j x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    (j l : Fin ((orders s).marks.length + 1)) (t u t' v : unitInterval) (ht : t ≠ 0)
    (he : P (radialSide N ⟨s, j⟩ u t) = P (radialSide N ⟨s, l⟩ v t')) :
    Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, j⟩ u t)) =
      Quot.mk (forestIdentification T.cells removed) (J.symm (radialSide N ⟨s, l⟩ v t')) := by
  have h := he
  simp only [radialSide, hP, OnePoint.coe_eq_coe] at h
  obtain ⟨ht', hcontact⟩ := (positive_sector_contact N hlevel B.bandsDisjoint
    (four_bank_band_midpoints_ne B) s cap Q j l t u t' v ht).mp h
  subst t'
  exact forest_class_of_radial_contact s J d W hslot j l u v t hcontact

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPositiveForestFibre
