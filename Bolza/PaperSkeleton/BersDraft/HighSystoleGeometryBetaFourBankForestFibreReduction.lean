/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankBaseForestFibre
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestSound
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPositiveForestFibre
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedWindowFibre
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchRange

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestFibreReduction

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsMarkedWindowFibre
open CutMeshEqualityPantsSectorTarget
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalFamilyDiskIncidence
open CutMeshPlanarNormalFiniteDiskAssembly CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalNormalizedSectorSource CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankBaseForestFibre HighSystoleGeometryBetaFourBankForestSound
open HighSystoleGeometryBetaFourBankNormalizedTreeCut HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankPatchRange HighSystoleGeometryBetaFourBankPositiveForestFibre
open HighSystoleGeometryBetaFourBankTailCoordinates (bandScore)
open HighSystoleGeometryBetaFourBankTargetOverlap (chamberClosure)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- On the marked normalized disk, the full forest fibre law is
 equivalent to the collision converse at radius zero in one chamber. -/
theorem four_bank_forest_fibre_iff_zero_radius {N : NormalizedChamberDisk A g hm}
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcapped : ∀ s, capped s = true → s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i)
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t) :
    let sew := fun x : N.Source => Quot.mk (forestIdentification T.cells removed) (J.symm x)
    (∀ x y, P x = P y ↔ sew x = sew y) ↔
      ∀ (s : FourBankChamberIndex B) (j l : Fin ((orders s).marks.length + 1)) (u v : unitInterval),
        P (radialSide N ⟨s, j⟩ u 0) = P (radialSide N ⟨s, l⟩ v 0) →
          sew (radialSide N ⟨s, j⟩ u 0) = sew (radialSide N ⟨s, l⟩ v 0) := by
  classical
  letI sectorFintype : Fintype (ChamberSector orders) := Fintype.ofFinite _
  letI sectorCompact (j : ChamberSector orders) :
      CompactSpace (NormalizedSectorSource (capped j.1) (g j)) :=
    (N.sectorChart j).symm.compactSpace
  intro sew
  refine ⟨fun h _ _ _ _ _ he => (h _ _).mp he, fun hzero x y => ⟨?_, ?_⟩⟩
  · intro he
    have hbaseEq (z : BandAttachment F) (w : N.Source) (h : P (familyBasePoint N.attach z) = P w) :
        sew (familyBasePoint N.attach z) = sew w :=
      four_bank_forest_class_of_base_collision cap Q hg P hbase hpatch J d W hslot z w h
    rcases familyAttachment_cover N.attach x with ⟨z, rfl⟩ | ⟨j, a, rfl⟩
    · exact hbaseEq z y he
    rcases familyAttachment_cover N.attach y with ⟨z, rfl⟩ | ⟨l, b, rfl⟩
    · exact (hbaseEq z _ he.symm).symm
    have heq : includeComplex ((Q j.1).map j.2 a) = includeComplex ((Q l.1).map l.2 b) := by
      simpa only [hpatch] using he
    have hs : j.1 = l.1 := by
      by_contra hne
      have hx : includeComplex ((Q j.1).map j.2 a) ∈ includeComplex '' chamberClosure B j.1.val :=
        mem_image_of_mem _ (patch_image_mem_chamber cap Q j a)
      have hy : includeComplex ((Q l.1).map l.2 b) ∈ includeComplex '' chamberClosure B l.1.val :=
        mem_image_of_mem _ (patch_image_mem_chamber cap Q l b)
      rw [heq] at hx
      have hd := four_bank_distinct_chamber_images B (s := j.1.val) (t := l.1.val)
        (fun h => hne (Subtype.ext h))
      exact disjoint_left.mp hd hx hy
    obtain ⟨s, j⟩ := j
    obtain ⟨s', l⟩ := l
    change s = s' at hs
    subst s'
    obtain ⟨⟨t, u⟩, ha⟩ :=
      normalizedSectorParameter_surjective (g ⟨s, j⟩) (hg ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) a
    obtain ⟨⟨t', v⟩, hb⟩ :=
      normalizedSectorParameter_surjective (g ⟨s, l⟩) (hg ⟨s, l⟩) (hm ⟨s, l⟩) (capped s) b
    change normalizedSectorParameter (g ⟨s, j⟩) (hm ⟨s, j⟩) (capped s) t u = a at ha
    change normalizedSectorParameter (g ⟨s, l⟩) (hm ⟨s, l⟩) (capped s) t' v = b at hb
    rw [← ha, ← hb] at he heq ⊢
    change P (radialSide N ⟨s, j⟩ u t) = P (radialSide N ⟨s, l⟩ v t') at he
    by_cases ht : t = 0
    · have ht' := ((Q s).fibre j l t u t' v).mp (OnePoint.coe_eq_coe.mp heq)
      have hv : t' = 0 := ht'.1.symm.trans ht
      rw [ht, hv] at he ⊢
      exact hzero s j l u v he
    · exact four_bank_forest_class_of_positive_contact hlevel s cap (Q s) P
        (fun j z => hpatch ⟨s, j⟩ z) J d W hslot j l t u t' v ht he
  · intro he
    have h := four_bank_pasted_eq_of_forest_class hcapped mark cap Q P hbase hpatch J d W hslot
      (x := J.symm x) (y := J.symm y) he
    simpa only [Homeomorph.apply_symm_apply] using h

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestFibreReduction
