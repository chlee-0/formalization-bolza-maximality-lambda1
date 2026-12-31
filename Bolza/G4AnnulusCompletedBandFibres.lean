/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusBandPatchContact
public import Bolza.CutMeshPlanarNormalBandAttachmentFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCompletedBandFibres

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandAttachmentFibres
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalSphereCapInversion CutMeshPlanarNormalFiniteDiskCharts
open CutMeshPlanarNormalFiniteDiskAssembly G4AnnulusBandPatchContact

variable {ι J : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {X : J → Type} [∀ j, TopologicalSpace (X j)]

variable (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
variable (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
variable {D : BandAttachment F ≃ₜ Disk} {C : ∀ j, X j ≃ₜ Disk}

/-- Attaching the sectors introduces no additional elements into a
band fibre. Every distinct point of such a fibre is the paired copy
on the marked middle side, including at a transverse end. -/
theorem completed_band_fibre
    (hd : Pairwise fun i j => Disjoint (closedBand (p i) (q i) (r i)) (closedBand (p j) (q j) (r j)))
    (hpq : ∀ i, p i ≠ q i) (A : DiskAttachingFamily D C) (s : J → ι → Bool)
    (G : ∀ j, X j → ℂ) (Gdisk : FamilyAttachment A → OnePoint ℂ)
    (hG : ∀ j y, G j y ∈ closure (strictChamber p q r (s j)))
    (houter : ∀ j y, G j y ∈ frontier (closure (strictChamber p q r (s j))) →
      y ∈ range (A.patchArc j))
    (hbase : ∀ x, Gdisk (familyBasePoint A x) = attachedBandMap F hR x)
    (hpatch : ∀ j y, Gdisk (familyPatchPoint A j y) = includeComplex (G j y))
    (x : BandAttachment F) (y : FamilyAttachment A) :
    Gdisk (familyBasePoint A x) = Gdisk y ↔
      y = familyBasePoint A x ∨ ∃ (i : ι) (t : LevelInterval (r i)) (b : Bool),
        x = bandMiddleSource F i b t ∧ y = familyBasePoint A (bandMiddleSource F i (!b) t) := by
  have hattach (j : J) (t : unitInterval) :
      attachedBandMap F hR (A.baseArc j t) = includeComplex (G j (A.patchArc j t)) := by
    have hglue : familyBasePoint A (A.baseArc j t) = familyPatchPoint A j (A.patchArc j t) :=
      Quot.sound ⟨(j, t), rfl, rfl⟩
    rw [← hbase, hglue, hpatch]
  have hrep (hy : Gdisk (familyBasePoint A x) = Gdisk y) :
      ∃ x', y = familyBasePoint A x' ∧ attachedBandMap F hR x = attachedBandMap F hR x' := by
    obtain ⟨u, rfl⟩ := Quot.exists_rep y
    rcases u with x' | ⟨j, v⟩
    · change Gdisk (familyBasePoint A x) = Gdisk (familyBasePoint A x') at hy
      rw [hbase, hbase] at hy
      exact ⟨x', rfl, hy⟩
    · change Gdisk (familyBasePoint A x) = Gdisk (familyPatchPoint A j v) at hy
      rw [hbase, hpatch] at hy
      obtain ⟨t, ht, he⟩ := patch_rep_of_band_image F hR hpq A s G hG houter hattach x j v hy
      exact ⟨A.baseArc j t, ht, he⟩
  constructor
  · intro h
    obtain ⟨x', rfl, he⟩ := hrep h
    rcases (attachedBandMap_fibre F hR hd x x').mp he with rfl | ⟨i, t, b, hx, hx'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, t, b, hx, congrArg (familyBasePoint A) hx'⟩
  · rintro (rfl | ⟨i, t, b, rfl, rfl⟩)
    · rfl
    · rw [hbase, hbase]
      exact (attachedBand_middle_image F hR i b t).trans
        (attachedBand_middle_image F hR i (!b) t).symm

end Bolza.G4AnnulusCompletedBandFibres
